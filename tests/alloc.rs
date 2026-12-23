//! Behaviour when the memory for a table cannot be allocated.
//!
//! The allocator of this test binary refuses requests above a limit, which
//! stands in for a machine that has run out of memory.

mod common;

use common::Rng;
use memento_filter::{Error, MementoFilter};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Largest request, in bytes, that is granted.
static LIMIT: AtomicUsize = AtomicUsize::new(usize::MAX);

struct Limited;

// SAFETY: every request is either passed on to `System` unchanged or refused
// by returning null, which the trait allows.
unsafe impl GlobalAlloc for Limited {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.size() > LIMIT.load(Ordering::Relaxed) {
            return std::ptr::null_mut();
        }
        System.alloc(layout)
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if layout.size() > LIMIT.load(Ordering::Relaxed) {
            return std::ptr::null_mut();
        }
        System.alloc_zeroed(layout)
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
}

#[global_allocator]
static ALLOCATOR: Limited = Limited;

/// The only test in this file: the limit applies to the whole process.
#[test]
fn a_table_that_cannot_be_allocated_is_an_error() {
    let build = |qbits| {
        MementoFilter::builder()
            .quotient_bits(qbits)
            .fingerprint_bits(12)
            .memento_bits(8)
            .build()
    };
    let mut rng = Rng(21);
    // Allocated up front: the vector must not be what hits the limit.
    let mut keys: Vec<u64> = Vec::with_capacity(1 << 16);
    let mut f = build(14).unwrap();

    // Enough for the slots of 2^14 (about 45 kB), not for those of 2^15.
    LIMIT.store(64 << 10, Ordering::Relaxed);
    assert!(matches!(build(15), Err(Error::InvalidParameters(_))));

    // `expand` reports the failure and leaves the filter alone.
    for _ in 0..1000 {
        let k = rng.next();
        f.insert(k).unwrap();
        keys.push(k);
    }
    assert_eq!(f.expand(), Err(Error::QuotientLimit));
    assert_eq!((f.quotient_bits(), f.len()), (14, 1000));

    // `insert` uses up the table it has before it gives up.
    let full = loop {
        let k = rng.next();
        match f.insert(k) {
            Ok(()) => keys.push(k),
            Err(e) => break e,
        }
    };
    assert_eq!(full, Error::Full);
    assert_eq!(f.quotient_bits(), 14);
    assert!(f.load_factor() > 1.0, "gave up at {}", f.load_factor());
    assert_eq!(f.len(), keys.len());

    // Growth resumes as soon as there is memory again.
    LIMIT.store(usize::MAX, Ordering::Relaxed);
    f.check_invariants().unwrap();
    f.insert(rng.next()).unwrap();
    assert_eq!(f.quotient_bits(), 15);
    f.check_invariants().unwrap();
    assert!(keys.iter().all(|&k| f.may_contain(k)));
}
