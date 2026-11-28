/*
 * The reference side of the comparison: drives the authors' C implementation
 * of Memento filter (https://github.com/n3slami/Memento_Filter) through the
 * same protocol as `benches/throughput.rs`, on the same keys and queries.
 * Built and run by `scripts/bench-reference.sh`; the protocol is described at
 * the top of `benches/throughput.rs`.
 *
 *     driver <log2 slots> <sparse|dense> <keys> [extra fingerprint bits]
 *
 * `keys` is the number of keys the Rust side needed to reach 90% load, so
 * both sides store exactly the same keys.
 *
 * This file only calls the reference's public API; it contains none of its
 * code and is licensed like the rest of this repository.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "memento.h"
#include "memento_int.h" /* completes the QF type, as in the reference's own benchmark */

static uint64_t rng_next(uint64_t *state) {
    *state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = *state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint64_t sparse_key(uint64_t *rng, uint64_t q) {
    (void)q;
    return rng_next(rng) >> 1;
}

static uint64_t dense_key(uint64_t *rng, uint64_t q) {
    uint64_t partition = rng_next(rng) % (1ULL << (q - 4));
    uint64_t low = rng_next(rng) & 1023;
    return (((partition * 0x9E3779B97F4A7C15ULL) >> 12) << 10) | low;
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static uint64_t sat_add(uint64_t a, uint64_t b) { return a + b < a ? UINT64_MAX : a + b; }
static uint64_t sat_sub(uint64_t a, uint64_t b) { return a < b ? 0 : a - b; }

static QF filter;
static uint64_t R, MASK;

static inline int may_contain(uint64_t k) {
    return qf_point_query(&filter, k >> R, k & MASK, QF_NO_LOCK) != 0;
}

/* Same dispatch as `query_memento` in the reference's own benchmark. */
static inline int may_contain_range(uint64_t lo, uint64_t hi) {
    if (lo == hi)
        return may_contain(lo);
    return qf_range_query(&filter, lo >> R, lo & MASK, hi >> R, hi & MASK, QF_NO_LOCK) != 0;
}

/* Fastest of several passes after a warm-up pass, in ns per call. */
#define BEST(result, inputs, count, body)                                      \
    do {                                                                       \
        uint64_t passes_ = 4000000 / ((count) ? (count) : 1);                  \
        if (passes_ < 1) passes_ = 1;                                          \
        if (passes_ > 200) passes_ = 200;                                      \
        double best_ = 1e300;                                                  \
        for (uint64_t pass_ = 0; pass_ <= passes_; pass_++) {                  \
            double start_ = now_ns();                                          \
            for (uint64_t i_ = 0; i_ < (count); i_++) {                        \
                uint64_t k = (inputs)[i_];                                     \
                body;                                                          \
            }                                                                  \
            double t_ = (now_ns() - start_) / (double)((count) ? (count) : 1); \
            if (pass_ > 0 && t_ < best_) best_ = t_;                           \
        }                                                                      \
        (result) = best_;                                                      \
    } while (0)

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: driver <log2 slots> <sparse|dense> <keys> [extra fp bits]\n");
        return 2;
    }
    uint64_t q = strtoull(argv[1], NULL, 10);
    const char *workload = argv[2];
    uint64_t n = strtoull(argv[3], NULL, 10);
    uint64_t extra = argc > 4 ? strtoull(argv[4], NULL, 10) : 0;
    uint64_t f = 10 + extra;
    uint64_t (*key)(uint64_t *, uint64_t);
    if (strcmp(workload, "sparse") == 0) {
        R = 5;
        key = sparse_key;
    } else if (strcmp(workload, "dense") == 0) {
        R = 10;
        key = dense_key;
    } else {
        fprintf(stderr, "workload must be sparse or dense\n");
        return 2;
    }
    MASK = (1ULL << R) - 1;

    if (!qf_malloc(&filter, 1ULL << q, q + f, R, QF_HASH_DEFAULT, 1380)) {
        fprintf(stderr, "qf_malloc failed\n");
        return 1;
    }
    qf_set_auto_resize(&filter, false);

    /* 1. Fill with the first n keys of the stream. */
    uint64_t rng = q * 77 + R;
    uint64_t *keys = malloc(n * sizeof(uint64_t));
    for (uint64_t i = 0; i < n; i++)
        keys[i] = key(&rng, q);
    uint64_t failed = 0;
    double start = now_ns();
    for (uint64_t i = 0; i < n; i++)
        failed += qf_insert_single(&filter, keys[i] >> R, keys[i] & MASK, QF_NO_LOCK) < 0;
    double insert = (now_ns() - start) / (double)n;
    if (failed) {
        fprintf(stderr, "%llu of %llu inserts failed\n", (unsigned long long)failed, (unsigned long long)n);
        return 1;
    }

    /* 2. Queries. */
    uint64_t qrng = 0xABCDEF + q;
    uint64_t *hits = malloc(n * sizeof(uint64_t));
    memcpy(hits, keys, n * sizeof(uint64_t));
    for (uint64_t i = n - 1; i >= 1; i--) {
        uint64_t j = rng_next(&qrng) % (i + 1);
        uint64_t t = hits[i];
        hits[i] = hits[j];
        hits[j] = t;
    }
    uint64_t probes = n < 2000000 ? n : 2000000;
    uint64_t *misses = malloc(probes * sizeof(uint64_t));
    for (uint64_t i = 0; i < probes; i++)
        misses[i] = (1ULL << 63) | rng_next(&qrng);
    uint64_t span = 1ULL << (R - 1);

    /* 3. Timed queries. */
    uint64_t lost = 0;
    volatile uint64_t sink = 0;
    double point_hit, point_miss, range_hit, range_miss1, range_miss2;
    BEST(point_hit, hits, probes, lost += !may_contain(k));
    BEST(point_miss, misses, probes, sink += may_contain(k));
    BEST(range_hit, hits, probes, lost += !may_contain_range(sat_sub(k, span / 2), sat_add(k, span / 2)));
    BEST(range_miss1, misses, probes, sink += may_contain_range(k, k | (span - 1)));
    BEST(range_miss2, misses, probes, sink += may_contain_range(k, sat_add(k, span)));
    if (lost) {
        fprintf(stderr, "false negatives: %llu\n", (unsigned long long)lost);
        return 1;
    }
    uint64_t fp_point = 0, fp_range = 0;
    for (uint64_t i = 0; i < probes; i++) {
        fp_point += may_contain(misses[i]);
        fp_range += may_contain_range(misses[i], misses[i] | (span - 1));
    }
    uint64_t bytes = qf_get_total_size_in_bytes(&filter);
    double load = (double)qf_get_num_occupied_slots(&filter) / (double)(1ULL << q);
    uint64_t slot_bits = qf_get_bits_per_slot(&filter);

    /* 4. Churn at full load. */
    uint64_t churn = probes / 4, bad = 0;
    start = now_ns();
    for (uint64_t i = 0; i < churn; i++)
        bad += qf_delete_single(&filter, hits[i] >> R, hits[i] & MASK, QF_NO_LOCK) != 0;
    double remove_ns = (now_ns() - start) / (double)(churn ? churn : 1);
    start = now_ns();
    for (uint64_t i = 0; i < churn; i++)
        bad += qf_insert_single(&filter, hits[i] >> R, hits[i] & MASK, QF_NO_LOCK) < 0;
    double reinsert = (now_ns() - start) / (double)(churn ? churn : 1);
    if (bad) {
        fprintf(stderr, "%llu churn operations failed\n", (unsigned long long)bad);
        return 1;
    }

    printf("impl=reference q=%llu workload=%s keys=%llu slot_bits=%llu bytes=%llu bits_per_key=%.2f "
           "load=%.3f insert=%.1f point_hit=%.1f point_miss=%.1f range_hit=%.1f range_miss1=%.1f "
           "range_miss2=%.1f remove=%.1f reinsert=%.1f fpr_point=%.5f fpr_range=%.5f\n",
           (unsigned long long)q, workload, (unsigned long long)n, (unsigned long long)slot_bits,
           (unsigned long long)bytes, (double)bytes * 8.0 / (double)n, load, insert, point_hit,
           point_miss, range_hit, range_miss1, range_miss2, remove_ns, reinsert,
           100.0 * (double)fp_point / (double)probes, 100.0 * (double)fp_range / (double)probes);
    return 0;
}
