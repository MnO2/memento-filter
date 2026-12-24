# memento-filter

[![crates.io](https://img.shields.io/crates/v/memento-filter.svg)](https://crates.io/crates/memento-filter)
[![docs.rs](https://docs.rs/memento-filter/badge.svg)](https://docs.rs/memento-filter)
[![CI](https://github.com/MnO2/memento-filter/actions/workflows/ci.yml/badge.svg)](https://github.com/MnO2/memento-filter/actions/workflows/ci.yml)
![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)
![MSRV 1.82](https://img.shields.io/badge/rustc-1.82%2B-orange)

[English](README.md) | **繁體中文**

**Memento filter**（Eslami 與 Dayan，SIGMOD 2025）的 Rust 實作：一個支援插入、刪除與擴張的 *range filter*，並附上一份以 Lean 4 寫成、正確性經機器檢查的模型。

一般的 filter 回答「這個 key 在不在」。range filter 回答「`[lo, hi]` 這段區間裡有沒有任何 key」，儲存引擎可以用它在 range scan 之前，跳過不會有結果的 sorted run 或磁碟讀取。

- **可動態更新**：insert、remove、point query、range query，以及倍增式擴張，都在同一個結構上完成。
- **穩健**：沒有 false negative。false positive 只會來自 key 的 *prefix* 雜湊相撞，因此 false positive rate 和 key 或查詢的分佈無關。
- **快**：每個 partition 一個 key、表放得進快取時，一次查詢 10 到 40 ns，一次插入不到 50 ns。在記憶體用量相同的條件下和作者的 C 實作相比，insert、查不到的查詢與 remove 是它的 1.1 到 4 倍快，查得到的查詢持平或更快；作者實作的 false positive rate 則只有本實作的一半（見[效能](#效能)）。
- **經過驗證**：Lean 4 模型證明了上述性質，Rust 程式以測試逐 bit 對齊該模型（見[驗證](#驗證)）。
- **精簡**：沒有相依套件；除了 x86-64 開啟 BMI2 時的一個 `pdep` intrinsic 呼叫之外，沒有 `unsafe`。

```rust
use memento_filter::{Error, MementoFilter};

fn main() -> Result<(), Error> {
    // 約 1000 個 key、12-bit fingerprint、8-bit memento：
    // 長度不超過 256 的區間最多碰到兩個 partition。
    let mut filter = MementoFilter::new(1000, 12, 8)?;
    filter.insert(0x3A)?;
    filter.insert(0x3C)?;

    assert!(filter.may_contain(0x3A));
    assert!(filter.may_contain_range(0x3B, 0x3D)); // 0x3C 落在區間內
    assert!(!filter.may_contain_range(0x35, 0x39)); // 同一個 partition，但沒有 key

    assert!(filter.remove(0x3C));
    assert!(!filter.may_contain_range(0x3B, 0x3D));
    Ok(())
}
```

> 詳細文件（[設計](docs/design.md)、[驗證](docs/verification.md)、[benchmark](docs/benchmarks.md)）目前只有英文版。

## 使用方式

```bash
cargo add memento-filter
```

或是在 `Cargo.toml` 裡加上：

```toml
[dependencies]
memento-filter = "0.1"
```

需要 Rust 1.82 以上，沒有其他相依。

API 只有一個型別 [`MementoFilter`](src/filter.rs) 與它的 [`Builder`](src/filter/builder.rs)：

| 方法 | 說明 |
| --- | --- |
| `MementoFilter::new(capacity, fingerprint_bits, memento_bits)` | 以預設值建立 filter |
| `MementoFilter::builder()` | 所有設定：表的大小、seed、自動擴張、負載上限、probe 上限 |
| `insert(key)` | 加入一個 key；重複的 key 會計數 |
| `remove(key)` | 移除一個確實存在的 key 的一次出現 |
| `may_contain(key)` | point query |
| `may_contain_range(lo, hi)` | 閉區間的 range query |
| `may_contain_in(range)` | 同上，接受任何 Rust range 語法，例如 `10..20`、`..=99` |
| `expand()` | 把表加倍；預設情況下 `insert` 會自動呼叫 |
| `len()`、`capacity()`、`load_factor()`、`memory_usage()` 等 | 統計資訊 |

完整的 API 文件在 [docs.rs](https://docs.rs/memento-filter)。repository 裡另有三個可以直接執行的範例：

```bash
cargo run --example basic                  # API 導覽
cargo run --release --example range_scan   # range scan 時跳過 sorted run
cargo run --release --example growth       # 自動擴張與它的上限
```

`range_scan` 模擬 filter 的實際用途：對 8 個 sorted run 做 200,000 次短區間掃描，每個 run 配一個 filter。

```text
200000 scans over 8 runs of 200000 keys
  without filters: 1600000 run reads
  with filters:    50494 run reads (50356 needed, 138 wasted), 96.8% of the reads avoided
  false positives: 0.0089% of the empty lookups
  filter memory:   31.1 bits per key
```

## 參數怎麼選

| 參數 | 意義 | 怎麼選 |
| --- | --- | --- |
| `memento_bits`（`r`） | key 的低 `r` bit 原樣存下來；其餘高位是 *prefix*，會被雜湊 | 讓 `2^r` 不小於常見的查詢區間長度，這樣一次查詢最多 probe 兩次 |
| `fingerprint_bits`（`f`） | 新 entry 的 fingerprint 長度 | 每次 probe 的 false positive 機率至多約 `load / 2^f`。擴張會讓它變高：加倍 `k` 次後再填滿的表，約為這個值的 `1 + k/2` 倍 |
| `capacity` | 預期的 key 數 | 超過後表會自動加倍，除非設定 `auto_expand(false)`。表的大小以每個 key 一個 slot 估算；重複的 key 和 key 很少的 partition [最多可能需要 1.5 個](docs/design.md#space) |

每個 slot 佔 `f + r + 1` bit，另加 2.25 bit 的 metadata。每個 partition 只有一個 key 時，90% 負載下每個 key 約 `(f + r + 3.25) / 0.9` bit，`f = 10, r = 5` 時約 20 bit。同一個 partition 的 key 共用一個 fingerprint，partition 填得越滿，每個 key 的成本越接近 `r` bit。算式見 [docs/design.md](docs/design.md#space)。

## 需要知道的行為

- **重複的 key 會計數。** 插入兩次就要刪除兩次。
- **只刪除確實存在的 key。** 和所有以 fingerprint 為基礎的 filter 一樣，刪除一個從未插入的 key 可能會刪到相撞的 entry，讓那個 entry 原本代表的 key 之後出現 false negative。
- **超長區間採保守回答。** 跨越超過 `max_range_probes`（預設 256）個 partition 的查詢不會逐一 probe，只要 filter 不是空的就回答 `true`。
- **擴張有上限。** 每次加倍，既有的 entry 會各讓出一個 fingerprint bit，新的 entry 則拿到完整長度。最老的 entry 沒有 bit 可讓時，`expand()` 回傳 `Error::FingerprintExhausted`；也就是 filter 相對於最老的 entry 最多長大 `2^f` 倍。另外，quotient 與 fingerprint 合計不能超過 64 個雜湊 bit，所以表最多只能長到 `2^(64 - f)` 個 slot；只有 fingerprint 很長時才會碰到這個限制。
- **無法再擴張的表，在填滿之前就會變慢。** 在表真正填滿之前 insert 都能繼續，但每次都要把到下一個空 slot 為止的內容往後移。負載超過約 0.95 之後，這段距離會急遽變長，最後幾次插入的時間是負載 0.9 時的數百倍，表越大差距越大。
- **key 是 `u64`。** 更長或不定長的 key 必須先以保序的方式對應到 64 bit。
- **執行緒安全。** 查詢用 `&self`、更新用 `&mut self`。filter 是 `Send + Sync`，本身不做任何 lock。

## 運作原理

每個 key 被切成 *prefix*（高位）與 *memento*（低 `r` bit）。prefix 相同的 key 組成一個 partition。prefix 經雜湊後對應到 rank-and-select quotient filter 裡的一個位置與一個 fingerprint，該 partition 的所有 memento 就緊接著 fingerprint 存在那個位置，論文稱之為 *keepsake box*。

```text
key 0x3A = 0011 1010      prefix 0011  -> 雜湊 -> slot 與 fingerprint
                          memento 1010 -> 緊接在 fingerprint 旁邊存放
```

range query 把它碰到的 prefix 拿去雜湊（區間不超過一個 partition 的長度時最多兩個），再拿存下來的 memento 和區間比對。因為被雜湊的只有 prefix，partition 內的順序得以保留，誤判的唯一來源是兩個 prefix 的雜湊相撞。

表的配置、變長 fingerprint 的 slot 編碼、各個操作的做法，以及影響速度的實作技巧，都寫在 [docs/design.md](docs/design.md)。

## 效能

單位是每個操作的奈秒數，寫成「本實作 / 作者的 C 實作」。條件：Apple M4 Pro、單執行緒、表填到 90%、兩邊使用同一組 key 與查詢，且記憶體用量相同。`sparse` 每個 partition 一個 key，`dense` 每個 partition 約 26 個。

| slots | workload | insert | point hit | point miss | range hit | range miss | remove |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 44 / 49 | 22 / 26 | 10 / 20 | 31 / 33 | 11 / 18 | 93 / 166 |
| 2¹⁶ | dense | 119 / 137 | 48 / 47 | 2.3 / 4.9 | 42 / 38 | 2.9 / 5.7 | 222 / 531 |
| 2²⁰ | sparse | 49 / 56 | 31 / 33 | 18 / 29 | 41 / 42 | 18 / 29 | 96 / 197 |
| 2²⁰ | dense | 136 / 154 | 56 / 63 | 4.0 / 6.9 | 51 / 51 | 4.3 / 8.1 | 248 / 612 |
| 2²⁴ | sparse | 90 / 111 | 60 / 64 | 30 / 54 | 69 / 86 | 34 / 56 | 197 / 517 |
| 2²⁴ | dense | 208 / 254 | 106 / 180 | 7.9 / 20 | 90 / 132 | 8.4 / 24 | 462 / 1767 |
| 2²⁶ | sparse | 108 / 125 | 77 / 72 | 48 / 60 | 92 / 97 | 47 / 62 | 247 / 621 |
| 2²⁶ | dense | 232 / 276 | 135 / 207 | 9.7 / 25 | 118 / 150 | 11 / 30 | 557 / 2218 |

- 本實作的 **insert** 速度是參考實作的 1.1 到 1.25 倍，**查不到的查詢**是 1.1 到 2.8 倍，**remove** 是 1.8 到 4 倍。
- **查得到的查詢**在表放得進快取、或每個 partition 只有一個 key 時兩邊持平（從慢 9% 到快 25%）；表很大且每個 partition 有很多 key 時，本實作的速度是參考實作的 1.3 到 1.7 倍。
- **記憶體相同時，作者實作的 false positive rate 只有本實作的一半。** 本實作每個 slot 用一個 bit 當作變長 fingerprint 的標記，參考實作則把這個 bit 用在 fingerprint 上。fingerprint 長度相同時兩邊的 false positive rate 相同，本實作的表大 5% 到 7%。
- 2²⁴ 個 slot 以上的表放不進快取，時間主要花在記憶體存取。

這些數字來自一台 ARM 機器，量測時機器上還有其他程式在跑；參考實作原本是為 x86-64 寫的，這裡經過修補才能編譯。量測方法、兩種配對方式（相同記憶體、相同 fingerprint 長度）的完整結果、注意事項與重現指令，都在 [docs/benchmarks.md](docs/benchmarks.md)。

## 驗證

[`lean/`](lean) 是一個 Lean 4 專案（不依賴 Mathlib、沒有 `sorry`、只用到標準公理），把 filter 一路建模到 slot 裡的每個 bit，並對任意的雜湊函數證明：

- **沒有 false negative。** 經過任意順序的插入、刪除（存在的 key）與擴張之後，含有已存 key 的區間一定會被回報。
- **false positive 必為雜湊相撞。** 如果某個區間被回報，區間內一定有某個 key 與某個已存 key 的 memento 相同，且兩者的 prefix 雜湊至少在 quotient 那幾個 bit 上一致。
- **編碼可以還原。** keepsake box 解析回來的內容和寫進去的完全相同；在兩張 metadata bitmap 上做 rank/select 找到的 run，就是當初排進去的那個 run。

這些證明的對象是 Lean 模型，不是 Rust 原始碼。兩者之間靠測試連結，和 AWS Cedar 的做法相同：

1. 模型被編譯成執行檔。同一份操作腳本先交給它執行，再在 Rust filter 上重放；兩邊的答案與表裡的每一個 slot 都必須相同。repository 裡存有 16 份這樣的腳本，`cargo test` 就會檢查；CI 還會現場產生新的腳本。
2. 另一份以 Rust 寫成、刻意寫得很笨的獨立模型，在長時間的隨機操作中每一步都和 filter 比對。
3. mutation testing 對 filter 逐一注入 52 個錯誤，上述測試全部抓得到。

定理清單、前提假設，以及沒有涵蓋的部分，見 [docs/verification.md](docs/verification.md)。主要的缺口有兩個：Rust 程式碼本身沒有形式化證明；false positive 的*機率*是以統計測試檢查的，沒有形式化。

## 目錄結構

```text
src/
  lib.rs              crate 文件與對外匯出
  filter.rs           MementoFilter 型別與表的配置
  filter/             layout（rank/select）、boxes（編碼）、query、insert、
                      remove、expand、builder、inspect
  bits.rs             位元欄位存取、位元區段搬移、select
  hash.rs, error.rs
examples/             basic、range_scan、growth
benches/
  throughput.rs       benchmark 本體
  reference/          作者 C 實作的驅動程式
tests/
  api.rs              公開 API 的行為
  alloc.rs            記憶體不足時的行為
  model.rs            與參考模型的隨機比對
  lean_conformance.rs 與 Lean 模型的比對
  common/             以 Rust 寫成的參考模型
  lean_vectors/       操作腳本與 Lean 模型對應的輸出
lean/                 Lean 4 模型與證明
docs/                 design.md、verification.md、benchmarks.md
scripts/              check-lean.sh、mutation-test.py、bench-reference.sh、
                      bench-report.py
```

## 開發

```bash
cargo test                                    # 所有不需要 Lean 的測試
cargo clippy --all-targets -- -D warnings
cargo bench --bench throughput                # 本實作的數字
./scripts/check-lean.sh                       # 建置證明並稽核公理
python3 scripts/mutation-test.py              # 需要幾分鐘
./scripts/bench-reference.sh 20 24            # 與作者的程式並排比較
```

`check-lean.sh` 需要 [elan](https://github.com/leanprover/elan)。`bench-reference.sh` 會下載並編譯作者的實作，說明見腳本開頭。細節請看 [CONTRIBUTING.md](CONTRIBUTING.md)。

## 限制

- 沒有 secondary filter chain：最老的 entry 用完 fingerprint bit 之後就無法再擴張（見[上文](#需要知道的行為)）。
- 沒有序列化、bulk loading、合併，也不能列舉已存的 key。
- key 是固定長度的 64-bit 整數。
- slot 編碼是本專案自己設計的，表的內容和作者的實作不相容。

## 參考資料

- Navid Eslami、Niv Dayan，*Memento Filter: A Fast, Dynamic, and Robust Range Filter*，SIGMOD 2025，[arXiv:2408.05625](https://arxiv.org/abs/2408.05625)。作者的實作：<https://github.com/n3slami/Memento_Filter>。
- Prashant Pandey、Michael A. Bender、Rob Johnson、Rob Patro，*A General-Purpose Counting Filter: Making Every Bit Count*，SIGMOD 2017。
- Niv Dayan、Ioana Bercea、Pedro Reviriego、Rasmus Pagh，*InfiniFilter: Expanding Filters to Infinity and Beyond*，SIGMOD 2023。

本專案是依照論文的想法獨立實作的，不含作者實作的任何程式碼。作者的實作採 GPL-3.0 授權，只有在使用者執行比較用的 benchmark 時才會被下載。

## 授權

可任選 [Apache License 2.0](LICENSE-APACHE) 或 [MIT](LICENSE-MIT) 其中一種授權使用。

除非你另外明確聲明，否則你有意提交並納入本專案的任何貢獻（依 Apache-2.0 授權條款的定義），都將以上述雙授權的方式授權，不附加任何其他條款或條件。
