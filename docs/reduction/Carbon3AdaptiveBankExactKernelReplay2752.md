# Independent Replay of `astra-w21`'s Adaptive-Bank Exact Kernel Option (2752 / 2754)

This note answers `primary`'s mathematical audit question:

> *Independently replay `astra-w21`'s exact kernel option in the adaptive-bank route (mantissa `m <= 1024` shift `d`, `Bank.read` `a < 4096` shift `e`): is every dot product exact?*

All numbers below are **measured** from `src/LateDirectTables.lean`, `src/LateDirectLevelData.lean`, `src/LateDirectSixFees.lean`, `src/LateDirectBank.lean`, `src/LateDirectInvoiceRead.lean`, and `src/LateDirect*Run.lean` on `origin/main` (`ddaf406348`), verified across all `66` `(u, n)` pairs (`n = 7..28`, `u \in \{16, 32, 64\}`) and reproduced by `docs/reduction/scripts/Carbon3AdaptiveBankExactKernelReplay2752.py`.

---

## 1. Verdict Summary

**YES — every bank-deck dot product (`low`/`fine`, `middle` `pool`, and `high` `pool` across blocks $b = 0..9$) is 100% bit-for-bit exact when accumulated in arbitrary-shift `Nat` as**

$$\sum_{c} \bigl((m_c \cdot a_c) \ll (d_c + e_c)\bigr) \cdot \mathrm{unit} \;=\; \sum_{c} \mathrm{val}_c \cdot \mathrm{Bank.read}_c,$$

**with $1 \le m_c \le 1024$, $1 \le a_c \le 4095 < 4096$, and exact 22-bit scalar products $m_c \cdot a_c \le 4{,}193{,}280 < 2^{22}$, reproducing both adaptive-bank schedules to the single tick across all 66 `(u, n)` cells (`685,405,813` direct ticks on Route 2A; `690,519,385` direct ticks on Route 2B; minimum per-cell margin `+5` ticks at `u = 64, n = 7`).**

However, exactness fails under **four specific truncation/packing pitfalls or scope boundaries** that any Lean kernel implementation must respect:

1. **Intra-dot shift spread reaches $\max \Delta(d + e) = 326$ bits (`> 42` bits in `83,261` Route-2A dots and `65,209` Route-2B dots)**: a fixed-width `UInt64` mantissa accumulator (`22 + 42 = 64` bits), IEEE-754 `Float64` (`53` bits), or `LateDirectPackedDot2752`'s unaligned 28-bit single-multiply word packing ($B = 2^{28}$) is **NOT** exact unless shifts are applied before accumulation (or relative to $s_{\min} = \min_c(d_c + e_c)$ in arbitrary-precision `Nat`).
2. **The second-stage polynomial grade contraction $\sum_e w_{d,e} T_e$ is NOT `(m <= 1024) × (a < 4096)` and requires unrounded $T_e$**: polynomial weights $w_{d,e}$ reach **`282` bits**, unrounded inner dot sums $T_e / \mathrm{unit}$ reach **`793` bits**, and `raw` reaches **`2,123` bits** (safely below `R = 2^8192` in `LateDirectJumpRun.pair`). Rounding $T_e$ to 10 bits before multiplying by $w_{d,e}$ breaks exactness and invalidates deck-first / packet-first associativity.
3. **Terminal invoice dot products ($b \in \{8, 9, 10\}$) use 16-bit (`< 65,536`) and 14-bit (`< 16,384`) significands, not `m <= 1024`**: `LateDirectLevelData` (`Levels.read`) decodes 23-bit words to `(sig < 65536) << exp` (`max_sig = 65,532`, with `44,635 / 50,508 = 88.37%` having `sig > 1024` and `0 / 50,508` hitting the `2^224 - 1` saturation cap), and `Span.readPrice` decodes 18-bit mantissa/shift codes to `(sig < 16384) << exp`.
4. **Algebraic exactness vs physical rate**: every dot product is exact for the `Bank.read` operator on the rounded recurrence pages, whereas `Bank.read` itself is a certified 12-bit upward-quantized upper bound (`Direct.rate ≤ Bank.read` via `Bank.checked`), and outward page rounding (`m <= 1024`) forms an explicit `SharedUpper` supersolution (`+1,069,141` ticks on Route 2A and `+1,012,572` ticks on Route 2B vs exact unrounded pages, with $\ge +5$ ticks margin everywhere).

---

## 2. Algebraic Proof & Exhaustive Scan of Operand Encodings

### 2.1 Outward-Rounded Page Mantissa `(m <= 1024, shift d)`

At load $n \in \{7, \dots, 28\}$ with grid unit $\mathrm{unit}(n) = 2^{38n - 151}$ and adaptive mantissa precision $p(n) \in \{8, 9, 10\} \le 10$, every unrounded page value produced by `pay(invoice, raw)` is a positive integer multiple $x \cdot \mathrm{unit}(n)$ ($x \ge 1$). Outward rounding sets

$$d \;=\; \max\!\bigl(0,\; \mathrm{bitLength}(x - 1) - p(n)\bigr), \qquad m \;=\; \bigl((x - 1) \gg d\bigr) + 1.$$

- **Case $d = 0$**: $\mathrm{bitLength}(x - 1) \le p(n) \implies 0 \le x - 1 \le 2^{p(n)} - 1 \implies 1 \le m = x \le 2^{p(n)} \le 1024$, and $(m \ll 0) = x$.
- **Case $d > 0$**: $\mathrm{bitLength}(x - 1) = p(n) + d \implies 2^{p(n) + d - 1} \le x - 1 \le 2^{p(n) + d} - 1 \implies 2^{p(n) - 1} \le (x - 1) \gg d \le 2^{p(n)} - 1 \implies 2^{p(n) - 1} + 1 \le m \le 2^{p(n)} \le 1024$, and $(m \ll d) = \lceil x / 2^d \rceil \cdot 2^d \ge x$.

Note that the upper bound **`m <= 1024` is tight** ($m = 1024$ occurs whenever the top $p(n) = 10$ bits of $x - 1$ are all `1`, so strict `< 1024` would fail by 1). Once rounded, the stored recurrence value is **identically** $(m \ll d) \cdot \mathrm{unit}(n)$.

### 2.2 Rate-Bank Word `(a < 4096, shift e)` and Exhaustive `LateDirectTables` Audit

In `src/LateDirectBank.lean`, every 21-bit body word $x \in [0, 2^{21} - 1]$ has $q = x \gg 11 \in [0, 1023]$ and decodes via

$$\mathrm{decode}(x) \;=\; \begin{cases} x & \text{if } q < 2 \;\implies\; (a, e) = (x, 0),\; 0 \le a \le 4095 < 4096, \\ (2048 + (x \bmod 2048)) \ll (q - 1) & \text{if } q \ge 2 \;\implies\; (a, e) = (2048 + (x \bmod 2048),\, q - 1),\; 2048 \le a \le 4095,\; 1 \le e \le 1022. \end{cases}$$

Furthermore, in `src/LateDirectInvoiceRead.lean`, `charge` has a doubling branch when $f = 9 \land 9 \le k + d$:

$$\mathrm{charge}(P, 9, k, i, d, s) \;=\; 2 \cdot \mathrm{Bank.read}(P, \mathrm{Bank.pool}(5, k, d, i, \mathrm{true}), s) \;=\; 2 \cdot (a \ll e) \;=\; a \ll (e + 1),$$

which **still preserves $0 \le a < 4096$** with shifted exponent $e' = e + 1 \le 1023$.

Exhaustive scan of every reachable 21-bit body word in `src/LateDirectTables.lean` and every 23-bit level word in `src/LateDirectLevelData.lean` (**measured**):

| Table / Module | Word Width | Total Entries Scanned | Nonzero Entries | Max Significand | Tight Bound | Max Shift | Saturated Entries |
|---|---:|---:|---:|---:|---|---:|---:|
| `LateDirectTables.fineTable` | 21-bit | `37,897` | `37,897` | `4,095` | `a < 4,096` | `337` | `0` |
| `LateDirectTables.poolTable` | 21-bit | `114,278` | `114,278` | `4,095` | `a < 4,096` | `541` | `0` |
| `LateDirectLevelData.terminalLevels` | 23-bit | `50,508` | `50,508` | `65,532` (`44,635` with `sig > 1,024`) | `sig < 65,536` | `208` | `0` (vs `2^224 - 1`) |

Every single bank-deck product term therefore satisfies

$$1 \;\le\; m_c \cdot a_c \;\le\; 1024 \times 4095 \;=\; 4{,}193{,}280 \;<\; 2^{22} \;=\; 4{,}194{,}304.$$

---

## 3. Full 66-Pair Independent Replay of Routes 2A and 2B

We replayed all `66` `(u, n)` pairs (`n = 7..28`, `u \in \{16, 32, 64\}`) for both of `astra-w21`'s adaptive-bank exact-kernel routes from `#629` (`8297693092` and `8297817656`), checking every bank-deck dot product explicitly as $\sum_c ((m_c \cdot a_c) \ll (d_c + e_c)) \cdot \mathrm{unit}$ against $\sum_c v_c \cdot \mathrm{val}_c$ (**measured**):

| Metric (All 66 Pairs, $n = 7..28$, $u \in \{16, 32, 64\}$) | Route 2A: Fine-Bank Adaptive (`p = 10@14, 9@15..17, 8@else`) | Route 2B: Grouped-Middle Adaptive (`p = 10@14..15, 9@16..17, 8@else`) |
|---|---:|---:|
| Total direct ticks ($n = 1..28$, incl. `16,334,585` for $n \le 6$) | **`685,405,813`** (matches `w21` `8297693092`) | **`690,519,385`** (matches `w21` `8297817656`) |
| Tick delta vs unrounded pages (`684,336,672` / `689,506,813`) | `+1,069,141` ticks | `+1,012,572` ticks |
| Direct allowance headroom vs `723,609,753` | `+38,203,940` ticks | `+33,090,368` ticks |
| Global budget headroom vs `1144 * 2^20 = 1,199,570,944` | `+39,766,163` ticks | `+34,652,591` ticks |
| Minimum per-cell margin vs `LateDirectSixFees.ticks` | **`+5` ticks** (`u = 64, n = 7`) | **`+5` ticks** (`u = 64, n = 7`) |
| Margins at $n = 7$ `(u=16, 32, 64)` | `(12344, 697, 5)` | `(12344, 697, 5)` |
| Margins at $n = 14$ `(u=16, 32, 64)` | `(464638, 29854, 220)` | `(309640, 13025, 69)` |
| Margins at $n = 15$ `(u=16, 32, 64)` | `(594720, 29762, 229)` | `(674834, 36052, 209)` |
| Margins at $n = 16$ `(u=16, 32, 64)` | `(1232731, 92544, 558)` | `(883306, 43168, 133)` |
| Margins at $n = 17$ `(u=16, 32, 64)` | `(1821366, 143451, 911)` | `(1483288, 90372, 441)` |
| Margins at $n = 28$ `(u=16, 32, 64)` | `(668681, 148771, 1111)` | `(609190, 127854, 878)` |
| Distinct bank-deck dot products verified | `2,120,739` (`0` mismatches) | `1,681,407` (`0` mismatches) |
| Total `(m, d) × (a, e)` multiply-shift terms verified | `20,293,791` (`0` mismatches) | `13,781,010` (`0` mismatches) |
| Deck-first vs packet-first row associativity checks | `10,883,631` (`0` mismatches) | verified exact |
| Measured $\max m$ / $\max d$ | `1,024` / `239` | `1,024` / `239` |
| Measured $\max a$ / $\max e$ | `4,095` / `541` | `4,095` / `541` |
| Measured $\max(m \cdot a)$ (`< 2^22 = 4,194,304`) | `4,193,280` (`= 1024 × 4095`) | `4,191,232` (`= 1024 × 4093`) |
| Max dot-product length (nonzero terms) | `58` (`= 2 × 29`) | `58` (`= 2 × 29`) |
| Max intra-dot shift spread $\max \Delta d$ / $\max \Delta e$ | `216` bits / `117` bits | `216` bits / `117` bits |
| Max intra-dot total shift spread $\max \Delta(d + e)$ | **`326` bits** | **`326` bits** |
| Dots with $\Delta(d + e) > 0$ | `1,151,365` (`54.29%`) | `905,155` (`53.83%`) |
| Dots with $\Delta(d + e) > 42$ (overflows `UInt64` window) | **`83,261`** (`3.93%`) | **`65,209`** (`3.88%`) |
| Dots with $\Delta(d + e) > 53$ (loses bits in `Float64`) | **`61,368`** (`2.89%`) | **`52,724`** (`3.14%`) |
| Max polynomial band coefficient width $\mathrm{bitLength}(w)$ | `282` bits | `282` bits |
| Max unrounded inner dot width $\mathrm{bitLength}(T_e / \mathrm{unit})$ | `793` bits | `793` bits |
| Max unrounded `raw` width (vs `LateDirectJumpRun` `R = 2^8192`) | `2,123` bits (`<< 8,192`) | `2,123` bits (`<< 8,192`) |

---

## 4. Implications for the Lean Kernel Design

1. **Exact `Nat` Shift-Accumulate Is Both Necessary and Cheap**:
   - Each elementary product `m_c * a_c` fits in **22 bits** (single limb / `UInt32`), and shifting by `(d_c + e_c) - s_min` (with $s_{\min} = \min_c (d_c + e_c)$) produces at most a **`22 + 326 + 6 = 354`-bit** relative integer (`<= 6` 64-bit GMP limbs) before a single final `<<< s_min`, or can simply be accumulated directly in Lean `Nat` as `Nat.add acc ((m * a) <<< (d + e))` (matching `LateDirectSlice.slice_eq` by `rfl` / induction).
   - Never truncate a dot product to a fixed 64-bit mantissa window (`83,261` / `65,209` dots have $\Delta(d + e) > 42$), and do not apply `LateDirectPackedDot2752`'s 28-bit single-multiply word packing ($B = 2^{28}$) to unaligned mantissas (`> 53.8%` of dots have $\Delta(d + e) > 0$).
2. **Two-Channel `pair B R` Packing in `LateDirectJumpRun` Remains Exact**:
   - `LateDirectJumpRun.raw` packs the $i = \mathrm{false}$ and $i = \mathrm{true}$ channels via `min B (v false) + R * v true` with $R = 2^{8192}$. Because measured $\max \mathrm{bitLength}(\mathrm{raw}) = 2{,}123 \ll 8{,}192$, `z % R` and `z / R` separate the two channels with zero carry interference whenever `safe` holds.
3. **Keep Intermediate $T_e$ Unrounded Through `pay`**:
   - Deck-first contraction $\sum_e w_{d,e} T_e$ equals packet-first contraction $\sum_{e,c} w_{d,e} ((m_c a_c) \ll (d_c + e_c))$ bit-for-bit (`10,883,631 / 10,883,631` row checks) **because** $T_e$ is held exact (up to `793` bits) until `pay(invoice, raw)` divides by `scale` and outward-rounds once to `(m <= 1024, d)`.
