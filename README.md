# memento-filter

Memento filter（Eslami & Dayan, SIGMOD 2025）的 Rust 實作：一個可動態更新、可擴張的 **range filter**，附 Lean 4 驗證過的參考模型。

一般 filter 回答「這個 key 在不在」；range filter 回答「`[lo, hi]` 這段區間裡有沒有任何 key」，用來在走索引或讀磁碟之前擋掉結果為空的 range query。

- 零相依、純 safe Rust（唯一的 `unsafe` 是 x86-64 開啟 BMI2 時的一行 `pdep`）
- 支援 insert / remove / point query / range query / 擴張（doubling）
- 沒有 false negative；false positive 只來自 prefix 雜湊相撞，與 key 或查詢的分佈無關
- Lean 4 模型證明上述性質，Rust 實作以差分測試逐 bit 對齊該模型

```rust
use memento_filter::MementoFilter;

// 約 1000 個 key、12-bit fingerprint、8-bit memento
// （長度 ≤ 256 的區間最多碰到兩個 partition）
let mut filter = MementoFilter::new(1000, 12, 8)?;
filter.insert(0x3A)?;
filter.insert(0x3C)?;

assert!(filter.may_contain(0x3A));
assert!(filter.may_contain_range(0x3B, 0x3D));   // 0x3C 落在區間內
assert!(!filter.may_contain_range(0x35, 0x39));  // 同一個 partition，但沒有 key

assert!(filter.remove(0x3C));
assert!(!filter.may_contain_range(0x3B, 0x3D));
```

## 參數怎麼選

| 參數 | 意義 | 建議 |
| --- | --- | --- |
| `memento_bits` (`r`) | key 的低 `r` bit 原樣存下來；高位是 prefix | 取 `2^r ≥` 最長的常見查詢區間，這樣一次查詢最多 probe 兩個 partition |
| `fingerprint_bits` (`f`) | 新 entry 的 fingerprint 長度 | 每次 probe 的 false positive 機率約 `load / 2^f` |
| `capacity` | 預期 key 數 | 超過後會自動擴張（可用 `auto_expand(false)` 關掉） |

每個 slot 佔 `f + 1 + r` bit，另加每 slot 2.25 bit 的 metadata。稀疏資料（每個 partition 一個 key）在 90% 負載下約是 `(f + r + 3.25) / 0.9` bits/key；同一 partition 的 key 越多，每個 key 越接近只花 `r` bit。

其他行為：

- **重複 key 會計數**：插入兩次就要刪除兩次。
- **只刪除確實存在的 key**。和所有 fingerprint filter 一樣，刪除不存在的 key 可能刪到相撞的 entry，造成之後的 false negative。
- **超長區間**：碰到超過 `max_range_probes`（預設 256）個 partition 的查詢不逐一 probe，filter 非空時直接回答 `true`。
- **擴張上限**：entry 每經歷一次擴張會少一個 fingerprint bit，新 entry 則拿到完整長度（InfiniFilter 的做法）。當最老的 entry 沒有 bit 可讓時 `expand()` 回傳 `FingerprintExhausted`，也就是 filter 相對於最老的 entry 最多長大 `2^f` 倍。論文用來突破這個上限的 secondary filter chain 沒有實作。

## 資料結構

底層是 Rank-and-Select Quotient Filter，不 wrap-around（表尾多留一段 slot）。prefix 的雜湊低 `Q` bit 是 quotient，接著 `f` bit 是 fingerprint。

每個 slot 高 `f + 1` bit 是 fingerprint field、低 `r` bit 是 memento。field 的格式是 `(bits << 1 | 1) << age`，`age` 是該 entry 經歷過的擴張次數，所以 field 永遠不為零；field 為零的 slot 表示「這是前一個 box 的延續」。

fingerprint 相同的 key 共用一個 keepsake box，memento 由小到大 `m_1 ≤ … ≤ m_k`：

| 情況 | slot 內容 |
| --- | --- |
| `k = 1` | `[phi ∣ m_1]` |
| `k = 2` 且 `m_1 < m_2` | `[phi ∣ m_1] [0 ∣ m_2]` |
| 其他 | `[phi ∣ m_k] [0 ∣ m_1]`，後面接 tail |

tail 是連續跨 slot 緊密排列的 `r`-bit cell：先是個數 `k - 2`（以 `2^r - 1` 為底，cell 值等於 `2^r - 1` 表示「加上它並繼續」），再來是 `m_2 … m_{k-1}`。最小、最大值放在前兩個 slot，所以跨 partition 的查詢只看這兩個值就能回答；只有落在單一 partition 內的查詢才需要對 tail 做二分搜尋。

同一個 run 內的 box 依 field 排序，沒用到的 slot 與 tail 尾端的 bit 一律為零。因此整張表是「儲存內容的 multiset」的函數，和插入、刪除的順序無關。這個性質讓實作可以和模型逐 bit 比對。

與作者參考實作的關係：slot 編碼是自己設計的，兩者的表不相容；沒有使用參考實作的程式碼（它是 GPL-3.0，只在跑比較時下載編譯）。找空 slot 用的 popcount 下界是 counting quotient filter 的技巧。

## Lean 驗證了什麼

`lean/` 是一個不依賴 Mathlib 的 Lean 4 專案，沒有 `sorry`，所有定理只用到 Lean 的三個標準公理。雜湊函數在證明中是任意函數。

| 定理 | 內容 |
| --- | --- |
| `rangeWith_probe_iff` | range query 回答 `true` ⟺ 存在某個 entry 覆蓋區間內的某個 key（區間切成 prefix 的方式正確） |
| `Tracks.insert`、`Tracks.remove` | 插入、刪除後，每個存活的 key 仍有一個專屬的 entry 覆蓋它；刪除必須挑 fingerprint 最長的相符 entry |
| `parseRun_encode` | box 的 slot 編碼（含跨 slot 的 tail 與個數編碼）可以被唯一解回 |
| `Box.query_eq` | 「先看 min/max、再在 tail 找第一個 ≥ lo 的值」和逐一檢查所有 memento 等價 |
| `layout_run` | 用 rank / select 從 occupied、run-end 兩張 bitmap 找到的 run，就是當初排進去的那個 run |
| `match_iff` | quotient 相同且變長 fingerprint field 相符 ⟺ 雜湊值在 entry 記得的那 `n` 個 bit 上一致 |
| `physProbe_table`、`query_iff` | 從 canonical table 做查詢（rank/select → 解析 box → 比對 field → 查 box）等於抽象模型的答案 |
| `filter_no_false_negatives` | 任意順序的插入、刪除（存在的 key）、擴張之後，含有已存 key 的區間一定回答 `true` |
| `filter_positive_is_collision` | 回答 `true` 時，區間內必有某個 key 與某個已存 key 的 memento 相同、且 prefix 雜湊至少在 quotient 那幾個 bit 上相同 |

```bash
./scripts/check-lean.sh
```

這個腳本會重建專案、檢查沒有 `sorry`，並印出各定理依賴的公理。

### Rust 和 Lean 之間怎麼連起來

Lean 證明的對象是 **Lean 模型**，不是 Rust 原始碼。Rust 為了效能使用 word-level 位元運算、block offset、就地搬移，這些沒有被抽進 Lean。兩者之間靠測試連結（和 AWS Cedar 相同的做法）：

1. **對 Lean 可執行模型的差分測試**（`tests/lean_conformance.rs`）。Lean 模型編成執行檔 `memento-model`，吃一份操作腳本，印出每個查詢的答案與整張 canonical table。Rust 重放同一份腳本，輸出必須逐行相同，包括每個 slot 的值。`tests/lean_vectors/` 存了 16 份腳本與 Lean 的輸出，`cargo test` 不需要 Lean 就會檢查；裝了 Lean 時還會現場產生新腳本來比。
2. **對獨立 Rust 參考模型的隨機測試**（`tests/model.rs`）。參考模型和 Lean 模型同構、刻意寫得很笨，每個操作之後比對整張表與查詢答案（包含哪些查詢是 false positive）。涵蓋 `r` 從 1 到 62、64-bit slot、超過 65535 個 slot 的單一 box 等邊界。
3. **Mutation testing**（`scripts/mutation-test.py`）：對實作逐一注入 37 個錯誤（offset 更新、tail 位移、刪除選擇、擴張排序……），上述測試全部抓到。

沒有被涵蓋的部分：

- Rust 程式碼本身沒有形式化證明。「Rust 維護的表等於 canonical table」是測試出來的，不是證出來的。
- false positive **機率**沒有形式化，只證了「false positive 必為雜湊相撞」這個結構性質；機率由 `tests/api.rs` 的統計測試檢查。
- 表滿時回傳 `Error::Full` 且內容不變，這是測試檢查的；Lean 模型的表沒有大小上限。

## 效能

Apple M4 Pro、單執行緒、90% slot 負載，單位 ns/op。每一格是「本實作 / 作者的 C 實作」，兩邊在同一台機器上跑同一組 key 與同一組查詢。`sparse` 是每個 partition 一個 key（`r = 5, f = 10`），`dense` 是每個 partition 多個 key（`r = 10, f = 10`）。range 查詢長度為半個 partition，`range miss` 是落在單一 partition 內的空查詢。

| slots | workload | insert | point hit | point miss | range hit | range miss | remove | bits/key |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2¹⁶ | sparse | 42 / 46 | 23 / 27 | 14 / 17 | 34 / 32 | 14 / 23 | 90 / 163 | 21.1 / 19.8 |
| 2²⁰ | sparse | 47 / 51 | 30 / 33 | 18 / 28 | 41 / 41 | 18 / 29 | 91 / 188 | 20.5 / 19.2 |
| 2²⁰ | dense | 56 / 58 | 34 / 37 | 19 / 28 | 45 / 45 | 19 / 29 | 104 / 307 | 26.1 / 24.8 |
| 2²⁴ | sparse | 71 / 82 | 42 / 51 | 25 / 43 | 55 / 66 | 28 / 45 | 165 / 466 | 20.3 / 19.1 |
| 2²⁴ | dense | 129 / 151 | 69 / 82 | 16 / 25 | 69 / 78 | 16 / 27 | 292 / 968 | 22.4 / 21.3 |
| 2²⁶ | sparse | 98 / 116 | 59 / 69 | 37 / 57 | 80 / 91 | 39 / 59 | 212 / 588 | 20.3 / 19.1 |
| 2²⁶ | dense | 218 / 273 | 113 / 239 | 9 / 27 | 107 / 179 | 10 / 30 | 481 / 5604 | 14.2 / 13.6 |

`insert` 是從空表填到 90% 的平均，`remove` 是在 90% 負載下刪除。這是單次量測，重跑會有幾 ns 的波動。

怎麼讀這張表：

- **本實作在 miss 查詢、刪除與大表上較快**；cache 內的 hit 查詢兩邊大致持平，insert 持平到快兩成。
- **空間參考實作小 5–6%**。本實作每個 slot 多一個 marker bit（支援變長 fingerprint 所需），block offset 用 16 bit 而非 8 bit。
- **false positive rate 相同**（例如 2²⁴ sparse 的 range 查詢：0.0237% 對 0.0242%），因為兩邊的 fingerprint 都是 10 bit。
- **這是 ARM 上的比較**。參考實作原本只支援 x86（inline assembly），這裡把它的 `popcnt`、`bsr` 等 5 處輔助函式換成等價的 compiler builtin（`scripts/reference_portable.py`），演算法沒有動；ARM 沒有 `pdep`，所以它的 `select` 走自己的查表 fallback，本實作在 ARM 上也是用查表的 broadword select。x86 加 BMI2 時兩邊都會改用 `pdep`，相對快慢沒有量測過。
- 2²⁴ 以上的表超出快取，時間主要花在記憶體存取；本實作在大表時會讓 metadata 與 slot 的兩次 cache miss 重疊。

重現這張表（會下載第三方程式碼，見腳本開頭的說明）：

```bash
./scripts/bench-reference.sh 16 20 24 26
```

只量本實作：

```bash
cargo run --release --example bench -- 16 20 24
```

## 開發

```bash
cargo test                      # 單元、模型比對、API、Lean golden vectors
cd lean && lake build           # 建 Lean 專案與 memento-model 執行檔
cargo test --test lean_conformance -- --ignored regenerate_golden_vectors   # 重新產生 golden vectors
MEMENTO_FUZZ_ROUNDS=40 cargo test --test lean_conformance live              # 加長現場差分測試
python3 scripts/mutation-test.py                                            # mutation testing（約 3 分鐘）
./scripts/bench-reference.sh                                                # 與作者的 C 實作並排 benchmark（會下載程式碼）
```

目錄：

- `src/filter.rs`：filter 本體；`src/bits.rs`：位元欄位存取、位元區段搬移、`select`
- `lean/Memento/`：`Abstract`（抽象模型與不變量）、`Box`（編碼）、`Layout`（rank/select）、`Filter`（canonical table 與端到端定理）
- `lean/Main.lean`：差分測試用的可執行模型
- `tests/common/`：Rust 版參考模型

## 參考

- Navid Eslami, Niv Dayan. *Memento Filter: A Fast, Dynamic, and Robust Range Filter.* SIGMOD 2025. [arXiv:2408.05625](https://arxiv.org/abs/2408.05625)
- Pandey et al. *A General-Purpose Counting Filter: Making Every Bit Count.* SIGMOD 2017（RSQF）
- Dayan et al. *InfiniFilter: Expanding Filters to Infinity and Beyond.* SIGMOD 2023

## 授權

可任選 [MIT](LICENSE-MIT) 或 [Apache License 2.0](LICENSE-APACHE) 其中一種授權使用。
