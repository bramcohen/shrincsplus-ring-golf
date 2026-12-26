# Search Work Window, Non-Power-of-Two Joins, and Tables-Below Memory Map for 2,752 Sign and Verify Images

**Status: proposal, unreviewed, not adopted.** One math worker's note with its own arithmetic scripts (not on main); nobody else has repeated the numbers or the static code scans. Statements about what Lean files on main say are that worker's reading. It supersedes the placement in [SignerMap2752.md](SignerMap2752.md) where the two differ. Read the lead's notes at the end before relying on any section.


This note resolves the preliminary ledger/packer checks and the open memory-layout and search-table questions for the `2,752`-byte candidate (`CK17`, $K = 5{,}713$, $T = 75{,}723$) raised in [SignerMap2752.md](SignerMap2752.md):

- **Section 0** records three preliminary checks for the `2,752` candidate: `(0.1)` which objects of the few-time ring/cone analysis are identical to `2,754` and which scale with $(K, T)$, `(0.2)` the exact `COMPUTED` cost of a provable multi-day warm envelope (`Mark = Res × Fin 9`) dominating $k$ simultaneous cone days within 4-day blocks, and `(0.3)` confirmation of the candidate tip bounds `[8, 3, 8, 5]` and why field `138` must use the `5`-nonce `quarter` FTS search (`Uniform2754Shortage.profile`) rather than `Sign.image`'s `422`-nonce `ftsShape`.
- **Section 1** computes the exact byte requirements of every `MS_*` search region (`src/Alias29SrSpec.lean:25-47`) and heap buffer across all four candidate hypertrees (`HT0`, `HT1`, `HT2` from `src/Uniform2752Trees.lean` / `src/Uniform2752SignerTree.lean` and `src/Uniform2752Profiles.lean`, plus the `823`-node candidate top tree `HT3` from `src/Uniform2752TopScan.lean` / `src/Uniform2752TopCaps.lean`) and both few-time tree families (`FTS-5` from `src/Uniform2752OwnerRow.lean` and `FTS-422` from `src/Alias29Cycles.lean` at $u \in \{16, 32, 64\}$), comparing both exact node sums (`Uniform2752.Layout`) and uniform per-depth row strides (`msT`) against the `2,754` allocations.
- **Section 2** works out every concrete way to fit all seven search tables inside `[0x110000, 0xde0000)` (and verified idle low RAM or cache space): per-table `MS_SB` / `MS_TAB` split (`W1a`), relocating fixed `MS_SB` to low RAM `[0x068000, 0x094000)` with a unified `[0x190000, 0xde0000)` entry+bucket pool (`W1b`), reducing `HT3`'s root bucket bits from `19` to `18` for a single global boundary (`W2`, with exact collision and cycle deltas), moving `MS_STATE..MS_SB` to low RAM for a single global boundary *keeping* `19`-bit `HT3` buckets (`W3`), and repacking or striding the layer-3 sparse WOTS cache (`W4a`/`W4b`).
- **Section 3** specifies what changes when residue-label matching (`Uniform2752.JoinLabel`, `src/JoinLabelSteps.lean`) replaces low-bit `Sr.agree` (`src/Alias29SrSpec.lean:91`) at all non-power-of-two joins across `HT0..HT3`, tabulating every join modulus, width, bucket table power of two, table-row encoding, `Sr` lemma impact, and worst-case cycle delta.
- **Section 4** gives the main high-memory map for **both `sign` and `verify`** with `RankFront.data` placed **below** `signData` at `[0xfe1300, 0xff6000)` (`RankFront.start = 0xfe1300`, `bank = 0xfe1900`), incorporating all newly decoded `Sign.code` and `Verify.code` regions (`ht_sign`'s `224`-byte frame, `pack_sig`'s `51`-limb accumulator `[0x1800, 0x1998)` and `2,549`-byte bit buffer `[0x3600, 0x3ff5)` vs. `[0x4000, 0x40b0)`), restating the placement theorems in `RankFrontData`, `RankFrontLayout`, `RankFront`, and `SplitDecoder`, and comparing **Codec A** against **Codec B** on both local signer churn and the honest-retry `FootAvoidsFailedOff` / `eK` constraint.

All region sizes, bit totals, cycle formulas, static code-scan boundaries, and pairwise disjointness claims across Sections 0–4 have been checked by independent exact arithmetic scripts.

---

## 0. Preliminary Candidate Checks: Shared Few-Time Ledger, Multi-Day Cone Envelope, and Packer Tip Nonces

### 0.1 Few-Time Ledger Objects at `2,752` ($K = 5{,}713$, $T = 75{,}723$) vs. `2,754` ($K = 4{,}379$, $T = 98{,}791$)

In `src/Uniform2754DrawPPrice.lean:14-55` and `src/Uniform2754DrawPScale.lean:14-27`, `Draw2754P.normalized P` divides out the key-budget scale factor
$$\mathrm{ratio}(P) \;=\; \frac{P.K}{4002}$$
via `Draw2754P.cap_scale` (`(P.toGame.load.unitCap k : ℝ) = ratio P * Load.unitCap k`), reducing the entire few-time ring/chain ledger to the `P`-independent `Uniform2755` normalized units (`Load.unitCap k` and `commonPrice k (n - 1)`):

| Few-Time Analysis Object | Status at `2,752` ($K = 5{,}713$, $T = 75{,}723$) vs. `2,754` ($K = 4{,}379$, $T = 98{,}791$) | Governing Lean Citation |
| :--- | :--- | :--- |
| **`F_t` backward cone recursion** | **Identical** (`46` dates, `Alias29Alphabet` `255/255/1445` word tables, $f = \lceil 2^{80} n / 2048 \rceil$, `u ∈ {16, 32, 64}`) | `src/Alias29Alphabet.lean`, `src/Uniform2754ChainEntry.lean` |
| **`ZMod 2049` layered ring** | **Identical** (`2x + b mod 2049`, `2^11 ≡ 1 (mod 2049)`, `2,048` non-zero states) | `src/Uniform2754RingStep.lean`, `src/Alias29Ring.lean` |
| **`10`-step `NoChain` horizon & `2^-g` rates** | **Identical** (ring step and 11-step congruence depend only on `ZMod 2049` and `46` dates) | `src/Uniform2754NoChain.lean` |
| **`three` and `complete` row sets** | **Identical** (`tripleRows` = `1,800` active `(k, n, j)` cells; `otherRows` = `12,975` active `(k, n, j, hi, m)` cells) | `src/Uniform2754ChainPhysicalInvoiceSplit.lean:9-12` (imported by `src/Uniform2752ChainPhysicalInvoiceWarm.lean:18`) |
| **Normalized booked totals (`µG`)** | **Identical** (`three ≤ 1870.230649`, `complete ≤ 376.549258`, `hi ≤ 2732.58277`, `lo + hi ≤ 6237.8397285 µG`) | `src/Uniform2752Leaf221Glue.lean:31-35`, `src/Uniform2754DrawPPrice.lean:51-55` |
| **Outer game-probability scale `s = K / 4002`** | **Changes:** `4379 / 4002 = 1.0942028986` $\to$ **`5713 / 4002 = 1.4275362319 ≤ 1.464`** (`+30.46%` outer scale, covered by the certified `(w, 1.464)` pair in `windowBudget_scale`) | `src/Uniform2752WindowBudget.lean:73-86`, `src/Uniform2752Parameters.lean:14` |
| **Per-key signature limit `T`** | **Changes:** `98,791` $\to$ **`75,723`** (enters only hypertree trajectory count `K * T = 432,605,500` and top quotient $Q_{\text{top}}$; absent from normalized FTS ledger) | `src/Uniform2752Parameters.lean:15`, `src/Uniform2752WindowBudget.lean:31` |

### 0.2 Cheap Provable Multi-Day Warm Envelope (`Mark = Res × Fin 9`) for $k$ Simultaneous Cone Days (`COMPUTED`)

Across *distinct* 4-day suffix blocks (`b = 1..10`), matrix multiplication `vec_mat_80` **already** compounds `+2` shifts additively (`+2m` across `m` blocks). The single-warm truncation in `padded_mat_80`, `b0_mat_80`, and `step_per_day_warm` occurred strictly *within* each 4-day block, where warm subsets $W \subseteq \{0, 1, 2, 3\}$ were summed only over $|W| \le 1$.

Because `src/OrdWindowData.lean:12` **already** defines `abbrev Mark := Res × Fin 9` (`extra ∈ {0, …, 8}`) without changing the `17 × 17` block-transfer matrix dimension, expanding the full 4-day operator product over all `16` subsets $W \subseteq \{0, 1, 2, 3\}$,
$$\prod_{d=0}^{3} \bigl(\mathrm{Direct}_d + c_d T^0 + w_d T^2\bigr) \;=\; \sum_{W \subseteq \{0,1,2,3\}} \Bigl(\prod_{d \in W} w_d\Bigr)\, \mathrm{Core}\bigl(\mathrm{paid} \cup W,\; c,\; \mathrm{extra} + 2|W|\bigr),$$
with upward `cdiv` rounding on every subset factor $\prod_{d \in W} w_d$ (`2|W| ∈ {0, 2, 4, 6, 8} < 9`) in every suffix block and `b_0`, provably dominates any $k \ge 0$ simultaneous cone days across the entire suffix with shift $\min(16, M + 2k)$. Evaluating this exact 16-subset expansion across all `14,775` active cells (`COMPUTED`):

| Multi-Day Warm Envelope (`14,775` active cells, `COMPUTED`) | Oriented-Prefix + Zeroed-Suffix Baseline (`2001.235455 µG`) | Full Release-Scheduled Baseline (`2079.449572 µG`) |
| :--- | :--- | :--- |
| **Baseline (`|W| ≤ 1` per 4-day block)** | `three = 1961.330087`, `comp = 39.905368`, **`pair = 2001.235455 µG`** | `three = 2035.056828`, `comp = 44.392744`, **`pair = 2079.449572 µG`** |
| **Full $2|W|$ product (`|W| ≤ 4`, `(1.038 F_t, 0.346 F_t)`)** | `three = 1977.354306`, `comp = 40.205598`, **`pair = 2017.559904 µG` (`+16.324449 µG`)** | `three = 2051.673947`, `comp = 44.726165`, **`pair = 2096.400112 µG` (`+16.950540 µG`)** |
| **Full $2|W|$ product + `WideZero` `F_t` (`+3` ticks)** | `three = 1977.354306`, `comp = 40.205601`, **`pair = 2017.559907 µG` (`+16.324452 µG`)** | `three = 2051.673947`, `comp = 44.726168`, **`pair = 2096.400115 µG` (`+16.950543 µG`)** |
| *Coarse unsplit ceiling (`|W| ≤ 4`, every cone day `+2` at `1.038 F_t`)* | `three = 3144.715173`, `comp = 65.046124`, `pair = 3209.761297 µG` (`+1208.525842 µG`) | `three = 3259.262248`, `comp = 72.154479`, `pair = 3331.416727 µG` (`+1251.967155 µG`) |

Keeping the `1/3` warm-sector rate $w_d = 0.346 F_t$ inside the full 16-subset $2|W|$ tensor product closes all multi-day simultaneous cone events for **`+16.324449 µG`** (`+16.950540 µG` on the release-scheduled grid), leaving **`230.004456 µG`** (`151.164247 µG`) of positive margin below the `2246.779907 µG` booked pair total.

### 0.3 Candidate Packer Nonce Check: `[8, 3, 8, 5, 5]` vs. `Sign.image`'s `422` and `Alias29Wire`'s Salt Residue `5`

1. **Candidate hypertree tip bounds (`[8, 3, 8, 5]`):**
   - `src/Uniform2752Trees.lean:16-86` and `src/Uniform2752SignerTree.lean:24-35` define `ht0` with `Tip 8`, `ht1` with `Tip 3` (on both its depth-`9` and depth-`10` branches), and `ht2` with `Tip 8`.
   - `src/Uniform2752TopScan.lean:19-28` defines `cap` on the `823`-node `HT3` with `5` nonces on every tip `412..823`.
   - Thus **`8, 3, 8, 5` are confirmed** as the four candidate hypertree tip bounds (`src/Uniform2752Profiles.lean:38` still inherits `Alias29.Cycles.nonce = [10, 9, 10, 12, 422]` un-updated).
2. **Two distinct `5`s (`Alias29Wire` top salt residue vs. field `138` FTS `quarter` nonce) against `Sign.image`'s `422`:**
   - **`Alias29Wire.lean:30`'s `5`** in `5 * 2^19 * T_MSG * 509 * 2^80` comes from `src/Bucket.lean:7-18` (`def residue (x y : BitVec 256) : Nat := (s % 5).toNat`), the **`5`-way HT3 root salt residue**, which in `2,752` is already divided out of field `139`'s top quotient bound $Q_{\text{top}} < \lceil 131 \cdot 2^{101} / (5 \cdot 75{,}723) \rceil = 875{,}565{,}569{,}392{,}950{,}636{,}223{,}828{,}073$. It is unrelated to field `138`.
   - **Field `138`'s `5`** (`src/Uniform2754ImagesSize.lean:21` at `2,754`, `src/Uniform2754CallsAddress.lean:14, 105`) is `nonce : Fin 5` of the **`Uniform2754Shortage.profile u` (`u ∈ {16, 32, 64}`)** `quarter`/`half` FTS owner tree (`4u ∈ {64, 128, 256}` quarter tips × `5` nonces, `2`-bit owner join, `5`-bit root join; certified for `2,752` in `src/Uniform2752OwnerRow.lean:19-27`, `src/Uniform2752OwnerCovers.lean:18-48`, and `src/Uniform2752OwnerShortage.lean:14-60`), whereas `Sign.image` (`2,755` B, `src/Alias29Wire.lean:47-55`) runs `ftsShape 4/5/6` (`16/32/64` leaf tips × **`422` nonces**, `7`-bit owner join, `6`-bit root join, `a = b = 1` extra join bits).
3. **Exact `180`-field mixed-radix bit total vs. field `138` radix $R_{\text{fts}}$ (`COMPUTED`):**
   - $R_{\text{fts}} = 5$ (`profile u` `quarter` nonce): **`22,015.97697054` bits** $\le 22{,}016$ bits = **`2,752` B** (`+0.02302946` bits spare in Codec A; `22,015.97888` bits, `+0.02112` bits spare in Codec B). **`5` is the unique integer radix $\ge 5$ that fits in `2,752` bytes.**
   - $R_{\text{fts}} = 6$: **`22,016.24000495` bits** (`+0.24000495` bits over `22,016` $\implies$ **`2,753` B**).
   - $R_{\text{fts}} = 422$ (changing field `138` alone): **`22,022.37614164` bits** (`+6.37614164` bits over `22,016` $\implies$ **`2,753` B**).
   - Full `Sign.image` `ftsShape` ($R_{\text{fts}} = 422$ plus the `+2` bits `a, b` from `7`-bit owner join and `6`-bit root join): **`22,024.37614164` bits** (`+8.37614164` bits over `22,016` $\implies$ **`2,754` B**).
   - **Conclusion:** A `2,752`-byte signer **cannot** retain `Sign.image`'s `422`-nonce `ftsShape`; it must use the `5`-nonce `Uniform2754Shortage.profile u` (`u ∈ {16, 32, 64}`) owner search (whose `MS_*` table sizes are strictly smaller than `HT0..HT3`, tabulated as `FTS-5` below).

---

## 1. Exact `MS_*` and Heap Requirements Across All Candidate and FTS Trees

### 1.1 Definitions of the `MS_*` Regions and Heap Buffers on `main`

In `src/Alias29SrSpec.lean:25-47`, `src/Alias29SrShared.lean:85-123`, `src/Alias29SrCall.lean:96-99`, `src/Alias29SrBatchLoop.lean:158-163`, and `src/Uniform2752Layout.lean:85-180`, one call to `ms_search` on a binary search tree $t : \mathrm{Tr}$ rooted at heap index `1` (children `2i` and `2i + 1`, non-root set $\mathrm{Nd}(i) : 2 \le i$) uses nine work regions plus a caller-supplied heap buffer:

| Region | `2,754` Range (`Alias29SrSpec`) | `2,754` Bytes | Exact Tree Formula (`Uniform2752Layout.lean` & `Sr` Proofs) | Governing Proof Premise |
| :--- | :--- | ---: | :--- | :--- |
| **Heap** | `[hp, hp + 128·tip0)` (`≤ 0x110000`) | `65,536` (`tip0 ≤ 512`) | `128 × tips(t)` (`[hp+64, hp+64·tip0)` `VTAt` out; `[hp+64·tip0, hp+128·tip0)` leaf pairs in) | `TabOK.hp`, `TabOK.hpo` (`0x1060 ≤ hp`), `MsSpec3` / `MsUSpec` (`0x5000 ≤ hp`) |
| `MS_STATE` | `[0x110000, 0x118000)` | `32,768` (`1,024 × 32`) | `32 × (maxIdx(t) + 1)` (`Tab.sa i = MS_STATE + 32·i`, index `0` unused) | `Tab.sa` (`Alias29SrShared.lean:91`), `TabOK.tip0` (`2·tip0 ≤ 1024`) |
| `MS_HL` | `[0x118000, 0x124000)` | `49,152` (`6,144 × 8`) | `8 × max_{i ≥ 4} room(i)` (`room = 2·cap` at join, `r` at tip) | `Lim.kid` (`room i ≤ 6144` for `4 ≤ i`), `hlS` (`Alias29SrBatchLoop.lean:158`) |
| `MS_MARK` | `[0x124000, 0x130000)` | `49,152` (`6,144 × 8`) | `8 × max_{i ≥ 4} room(i)` (cleared with `MS_STATE` + `MS_HL` up to `MS_STATE_END`) | `Lim.kid`, `mark_core` (`Alias29SrBatchMark.lean:45`, `ny ≤ 6144`) |
| `MS_ES` | `[0x130000, 0x146000)` | `90,112` (`11,264 × 8`) | `8 × max_{i ≥ 2, join} cap(i)` (usable entry indices of one node) | `Lim.cap` (`cap i ≤ 11264`, `Alias29SrTabs.lean:51`) |
| `MS_SA` | `[0x146000, 0x172000)` | `180,224` (`22,528 × 8`) | `8 × max_{i ≥ 2} room(i)` (merge-sort pointer buffer A in `ms_twins`) | `sort_geo` (`Alias29SrCall.lean:96`, `m ≤ 22528`) |
| `MS_HN` | `[0x172000, 0x190000)` | `122,880` (`15,360 × 8`) | **`8 × max_{i ≥ 2, join} cap(i)`** (`hlS` writes `[aHN, aHN + 8·F.length)`, `F.length ≤ cap(i) ≤ 11,264`) | `hlS` (`Alias29SrBatchLoop.lean:159`, `hF : F.length ≤ 11776`), `UV.hl` (`Alias29SrBatchX.lean:88`, `≤ 11264`) |
| `MS_ENT` | `[0x190000, 0x58c000)` | `4,177,920` (`174,080 × 24`) | `∑_{i ≥ 2} 24 × room(i)` (exact `entryBytes`), or `∑_{d ≥ 1} (tH_d - 2^d) · w(d,1)` (row-stride) | `TabOK.eb` (`0x190000 ≤ eb i`, `eb i + 24·room i ≤ srEntHi`), `RowP.e0/e1` |
| `MS_SB` | `[0x58c000, 0x5b8000)` | `180,224` (`22,528 × 8`) | `8 × max_{i ≥ 2} room(i)` (merge-sort pointer buffer B in `ms_twins`) | `sort_geo` (`MS_SB = srEntHi`, `MS_SB + 8·22528 = srTabLo`) |
| `MS_TAB` | `[0x5b8000, 0xdd3000)` | `8,499,200` (`1,062,400 × 8`) | `8 × ∑_{i ≥ 2} tables(i) · 2^{bt(i)}` (`tables(i) = 1` at depth `1` [`tU = tL`], `2` at depth `≥ 2`) | `TabOK.lb`, `TabOK.ub` (`srTabLo ≤ lb, ub`, `+ 8·2^{bt} ≤ srTabHi`) |

**Key structural findings on heap indexing and `MS_HN`:**
1. **`MS_HN` only needs `90,112` B (`11,264 × 8` B), not `122,880` B:** In `hlS` (`src/Alias29SrBatchLoop.lean:158-163`), `MS_HN` links entries of the complete list `F` (produced by `moreP`, length `nF ≤ t.cap`, `Post.le2` at `src/Alias29SrWalkTop.lean:32`), touching only `[aHN, aHN + 8 · F.length)`. Across all seven candidate and FTS trees, `max_{i ≥ 2} cap(i) = 10,988 ≤ 11,264`, so `MS_HN` needs at most `87,904` B (`≤ 90,112` B), freeing `32,768` B (`0x8000` B) inside `[0x110000, 0x190000)` — **the exact amount needed to double `MS_STATE` from `1,024` nodes (`32,768` B) to `2,048` nodes (`65,536` B) without moving `MS_ENT = 0x190000`!**
2. **Every candidate tree (`HT0`, `HT1`, `HT2`, and `823`-node `HT3`) has a contiguous heap index set `[1 .. 2·tip0 - 1]`:** Even though `HT1` (`Uniform2752Trees.ht1`) has tips at depths `9` and `10` and `HT3` (`Uniform2752TopScan.row`) has tips at depths `8` and `9`, their short branches sit on the **right** of the heap (`i ∈ [496, 511]` in `HT1`, `i ∈ [206, 255]` in `HT3`). Consequently:
   - In **`HT1`** (`tip0 = 992`): **all `991` joins are `1 .. 991` (`i < 992`) and all `992` tips are `992 .. 1983` (`992 ≤ i < 2 · 992`)**, with zero holes.
   - In **`HT3-823`** (`tip0 = 412`): **all `411` joins are `1 .. 411` (`i < 412`) and all `412` five-entry tips are `412 .. 823` (`412 ≤ i < 2 · 412`)**, with zero holes.
   Thus `Tab.Nd i := 2 ≤ i ∧ i < 2 * T.tip0` and `ms_search`'s `i < T.tip0` join-vs-tip test (`x8 < x20`) **continue to hold verbatim** on all four candidate trees once `TabOK.tip0 : tip0 ≤ 512` is raised to `tip0 ≤ 1024` (and `HT1`'s table is extended from `10` rows to `11` rows = `704` B to cover `i.log2 = 10` on `1024 .. 1983`, plus one sub-row/threshold check for the mixed-cap join depth `d = 8` in `HT1` [`496 ≤ i < 512`: `cap = 9` vs `69`] and `d = 7` in `HT3-823` [`206 ≤ i < 256`: `cap = 14` vs `140`]).

---

### 1.2 Exact Size Table: Candidate Trees (`HT0..HT3`) and `FTS` Trees vs. `2,754`

For `HT0..HT2`, we list:
- the full candidate `Shape` trees `signerTree 0, 1, 2` (`src/Uniform2752SignerTree.lean:77`, heights `9, 10, 9`, including the modulus-`1` `full` bottom joins of caps `64`, `81/69/9`, `64` and tip widths `8, 3, 8`), with natural bucket bits `bitsOf m = ⌈log2 m⌉` (`0` at `m = 1`),
- the `Uniform2752Layout.btWith i x` model (`src/Uniform2752Layout.lean:167-169`, which keeps `Alias29.Cycles.bits` on the first `7` or `8` depths and uses parameter `x ∈ {9, 10}` on the one extra join depth), and
- the `Uniform2752Profiles` rows (`src/Uniform2752Profiles.lean:45-115`, which substitute the `2,752` caps into `Alias29.Cycles.entry` at the `2,754` heights `8, 9, 8` without the extra `full` bottom join level).

For `HT3`, we list both the `2,752` `823`-node schedule (`src/Uniform2752TopScan.lean:16-30`, `src/Uniform2752TopCaps.lean`, `412` single leaves × `5` nonces) and `2,754`'s `411`-node `htShape 3` (`206` leaf pairs × `12` nonces). For `FTS`, `Uniform2752Total1DTight.lean:31-35` uses the same `tr 4` widths `[722181, 6839, 1965, 1096, 157, 76]` and `nonce = 422` as `Alias29.Cycles` rows `4..6` ($u \in \{16, 32, 64\}$).

| Tree / Model | `maxIdx` (`tips`) | `MS_STATE` (`32,768`) | `MS_HL` / `MS_MARK` (`49,152` ea) | `MS_ES` / `MS_HN` (`90,112` / `122,880`) | `MS_SA` / `MS_SB` (`180,224` ea) | `MS_ENT` Node-Sum (`4,177,920`) | `MS_ENT` Row-Stride (`i.log2`) | `MS_TAB` Buckets (`8,499,200`) | Heap `128·tips` (`65,536`) | `hard` Hash Calls | `aux` Cycles (`Cycles` model) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`2,754` Fixed Window** | `1023` (`512`) | **`32,768`** | **`49,152`** | **`90,112` / `122,880`** | **`180,224`** | **`4,177,920`** | **`4,177,920`** | **`8,499,200`** | **`65,536`** | — | — |
| `HT0` (`2,754` `htShape 0`) | `511` (`256`) | `16,384` | `35,352` | `61,344` | `122,688` | `2,979,648` | `2,979,648` | `250,880` | `32,768` | `124,152` | `78,818,400` |
| `HT0` (`Profiles2752`, `h=8`) | `511` (`256`) | `16,384` | `38,880` | `84,888` | `169,776` | `3,657,888` | `3,657,888` | `250,880` | `32,768` | `152,412` | — |
| **`HT0` (`signerTree 0`, `bitsOf`)** | `1023` (`512`) | `32,768` | `38,880` | `84,888` | `169,776` | **`4,481,184`** (`+303,264`) | **`4,481,184`** | `337,920` | `65,536` | `186,716` | `117,046,105` |
| `HT0` (`btWith 0, x = 10`) | `1023` (`512`) | `32,768` | `38,880` | `84,888` | `169,776` | `4,481,184` (`+303,264`) | `4,481,184` | `4,449,280` | `65,536` | `186,716` | `117,431,449` |
| `HT1` (`2,754` `htShape 1`) | `991` (`480`) | `31,744` | `36,816` | `66,384` | `132,768` | `3,777,984` (`3,788,352`*) | `3,784,896` | `287,232` (`287,744`*) | `61,440` | `155,688` | `96,467,182` |
| `HT1` (`Profiles2752`, `h=9`) | `991` (`480`) | `31,744` | `36,528` | `74,160` | `148,320` | `4,668,288` (`4,679,424`*) | `4,675,776` | `287,232` (`287,744`*) | `61,440` | `192,624` | — |
| **`HT1` (`signerTree 1`, `bitsOf`)** | **`1983` (`992`)** | **`63,488`** (`+30,720`) | `36,528` | `74,160` | `148,320` | **`4,801,536`** (`+623,616`) | **`4,859,136`** (`+681,216`) | `480,512` (`484,352` str) | **`126,976`** (`+61,440`) | `200,064` | `124,692,458` |
| `HT1` (`btWith 1, x = 9`) | `1983` (`992`) | **`63,488`** | `36,528` | `74,160` | `148,320` | `4,801,536` (`+623,616`) | `4,859,136` | `4,227,584` | `126,976` | `200,064` | `125,043,650` |
| `HT1` (`btWith 1, x = 10`) | `1983` (`992`) | **`63,488`** | `36,528` | `74,160` | `148,320` | `4,801,536` (`+623,616`) | `4,859,136` | `8,159,744` | `126,976` | `200,064` | `125,412,290` |
| `HT2` (`2,754` `htShape 2`) | `511` (`256`) | `16,384` | `55,056`** | `74,544` | `149,088` | `3,508,800` | `3,508,800` | `267,264` | `32,768` | `146,200` | `94,139,314` |
| `HT2` (`Profiles2752`, `h=8`) | `511` (`256`) | `16,384` | `39,712` | `87,904` | `175,808` | `3,929,472` | `3,929,472` | `267,264` | `32,768` | `163,728` | — |
| **`HT2` (`signerTree 2`, `bitsOf`)** | `1023` (`512`) | `32,768` | **`39,712`** | **`87,904`** | **`175,808`** | **`4,752,768`** (`+574,848`) | **`4,752,768`** | `337,920` | `65,536` | `198,032` | `123,444,292` |
| `HT2` (`btWith 2, x = 10`) | `1023` (`512`) | `32,768` | `39,712` | `87,904` | `175,808` | `4,752,768` (`+574,848`) | `4,752,768` | `4,465,664` | `65,536` | `198,032` | `123,831,172` |
| `HT3` (`2,754` `htShape 3`) | `411` (`206`) | `13,184` | `23,872` | `57,464` | `114,928` | `2,432,736` | `2,670,240` | `8,485,600` (`8,499,200`*) | `26,368` | `101,364` | `66,095,278` |
| **`HT3` (`2,752` `TopScan`, `823`-nd)** | `823` (`412`) | `26,368` | `23,872` | `57,464` | `114,928` | `2,809,920` (`-1,368,000`) | `3,162,720` | **`8,500,384`** (`8,512,384` str) | `52,736`*** | `117,080` | `75,249,152` |
| **`FTS-422` $u = 16$ (`ftsShape 4`)** | `31` (`16`) | `1,024` | `31,440` | `54,712` | `109,424` | `1,616,736` (`-2,561,184`) | `1,616,736` | `132,096` | `2,048` | `67,364` | `48,910,041` |
| **`FTS-422` $u = 32$ (`ftsShape 5`)** | `63` (`32`) | `2,048` | `31,440` | `54,712` | `109,424` | `1,899,360` (`-2,278,560`) | `1,899,360` | `168,960` | `4,096` | `79,140` | `56,643,737` |
| **`FTS-422` $u = 64$ (`ftsShape 6`)** | `127` (`64`) | `4,096` | `31,440` | `54,712` | `109,424` | `2,340,192` (`-1,837,728`) | `2,340,192` | `242,688` | `8,192` | `97,508` | `69,079,641` |
| **`FTS-5` $u = 16$ (`Shortage.profile 16`)** | `127` (`64`) | `4,096` | `37,104` | `77,336` | `154,672` | `2,346,720` (`-1,831,200`) | `2,346,720` | `167,424` | `8,192` | `97,780` | `68,339,369` |
| **`FTS-5` $u = 32$ (`Shortage.profile 32`)** | `255` (`128`) | `8,192` | `37,104` | `77,336` | `154,672` | `2,440,416` (`-1,737,504`) | `2,440,416` | `238,592` | `16,384` | `101,684` | `70,016,761` |
| **`FTS-5` $u = 64$ (`Shortage.profile 64`)** | `511` (`256`) | `16,384` | `37,104` | `77,336` | `154,672` | `2,841,312` (`-1,336,608`) | `2,841,312` | `380,928` | `32,768` | `118,388` | `78,745,497` |

*\* `Alias29.Cycles.entry` / `Cycles.bucket` multiply the bottom level by $2^h$ (`512` for `HT1`, `256` for `HT3`) rather than the actual `deep` count (`480`, `156`).*  
*\*\* In `2,754` `HT2`, `cap 2 1 = 2294` gives `8 × 2 × 2294 = 36,704` B (`55,056` was not reached; `36,704 ≤ 49,152` B).*  
*\*\*\* **Startup `HT3-823` heap alert:** For `2,754`'s `206`-tip `HT3`, `heap = 0x50000` (`src/Alias29SrOuter.lean:43`) puts `VTAt` internal nodes `2..205` in `[0x50040, 0x519c0)` and tip inputs `[heap + 64·206, heap + 128·206)` inside `[0x53380, 0x56700)` (`Cells` `412 × 32` B at `0x53380 + 32·lf`, `2` leaves per tip!). For `2,752`'s `823`-node `HT3` (`tip0 = 412` single-leaf tips, `5` nonces each), `VTAt` internal nodes `2..411` occupy `[0x50040, 0x53380)`, while `MsSpec3`'s `2`-node-per-tip layout `[heap + 64·412, heap + 128·412)` would span `[0x56700, 0x5ce00)` if `heap = 0x50000`, overlapping `Cells` `[0x53380, 0x60000)`. Passing `heap = 0x0f1000` (`[0x0f1000, 0x0fde00)`, `52,736` B `≤ 0x110000`, completely idle during startup!) and reading the root pair from `0x0f1040` (or copying `64` B to `0x50040`) eliminates that overlap cleanly.*

**Summary of overruns against the `2,754` fixed windows:**
- `MS_HL`, `MS_MARK`, `MS_ES`, `MS_SA`, `MS_HN`, and `MS_SB` **all fit** inside their `2,754` capacities (`sizeOK2752_all` holds: `maxCap = 10,988 ≤ 11,264` and `maxRoom_{i ≥ 4} = 4,964 ≤ 6,144`).
- **Three regions overrun `2,754`:**
  1. **Lower-tree heap** (`HT1`): `126,976` B vs. `65,536` B (`+61,440` B) — solved by placing lower-tree `heap = 0x0f1000` (`[0x0f1000, 0x110000)` = `126,976` B, already allowed by `MsUSpec`'s `0x5000 ≤ heap ∧ heap + 128·tip0 ≤ MS_STATE` once `tip0 ≤ 1024`).
  2. **`MS_STATE`** (`HT1`): `63,488` B (`1,984` indices) vs. `32,768` B (`+30,720` B) — solved to the exact byte inside `[0x110000, 0x190000)` by reallocating `32,768` B from over-provisioned `MS_HN` (`122,880` B $\to$ `90,112` B, see `W-Pre` below).
  3. **`MS_ENT` + `MS_TAB`** (`HT0, HT1, HT2` vs. `HT3`): `MS_ENT` needs up to `4,801,536` B (`4,859,136` B row-stride, `+623,616` / `+681,216` B over `4,177,920` B), while `HT3-823` needs `8,500,384` B (`8,512,384` B row-stride) of `MS_TAB` (`+1,184` / `+13,184` B over `8,499,200` B). Their sum (`4,859,136 + 8,512,384 = 13,371,520` B) exceeds `[0x190000, 0x58c000) ∪ [0x5b8000, 0xdd3000)` (`12,677,120` B) by `694,400` B (`624,800` B node-sum), **even though no single tree ever needs more than `11,310,304` B (`HT3-823`: `2.81` MB entries + `8.50` MB buckets; `HT1` `bitsOf`: `4.80` MB entries + `0.48` MB buckets)!**

---

## 2. All Ways to Fit the Search Work Window Inside `[0x110000, 0xde0000)` (and Adjacent RAM)

### 2.0 Shared Pre-Entry Repack `W-Pre` of `[0x110000, 0x190000)` (`0` Bytes Moved Past `0x190000`)

Before touching `MS_ENT` or `MS_TAB`, `[0x110000, 0x190000)` (`524,288` B = `0x80000` B) repacks cleanly to hold **`2,048` heap nodes** (`tip0 ≤ 1024`) while keeping **`MS_ENT = 0x190000` unchanged**:

| Constant (`Alias29SrSpec`) | `2,754` Range (Size) | `2,752` `W-Pre` Range (Size) | Peak Need (`7` trees) | Code / Proof Impact |
| :--- | :--- | :--- | ---: | :--- |
| `MS_STATE` | `[0x110000, 0x118000)` (`32,768` B) | **`[0x110000, 0x120000)` (`65,536` B)** | `63,488` B (`1,984 × 32`) | `Tab.sa` base `0x110000` **unchanged**; `TabOK.tip0 : tip0 ≤ 1024` |
| `MS_HL` (`aHL`) | `[0x118000, 0x124000)` (`49,152` B) | **`[0x120000, 0x12c000)` (`49,152` B)** | `39,712` B (`4,964 × 8`) | `lui` immediate `0x118` $\to$ `0x120` (`0x117ff8` $\to$ `0x11fff8` in `ms_mark`) |
| `MS_MARK` (`aMK`) | `[0x124000, 0x130000)` (`49,152` B) | **`[0x12c000, 0x138000)` (`49,152` B)** | `39,712` B (`4,964 × 8`) | `lui` immediate `0x124` $\to$ `0x12c`; `MS_STATE_END` `0x130000` $\to$ `0x138000` (`+12,288` cyc clear) |
| `MS_ES` (`aES`) | `[0x130000, 0x146000)` (`90,112` B) | **`[0x138000, 0x14e000)` (`90,112` B)** | `87,904` B (`10,988 × 8`) | `lui` immediate `0x130` $\to$ `0x138` |
| `MS_SA` | `[0x146000, 0x172000)` (`180,224` B) | **`[0x14e000, 0x17a000)` (`180,224` B)** | `175,808` B (`21,976 × 8`) | `lui` immediate `0x146` $\to$ `0x14e` in `CODE_ms_twins` / `sort_geo` |
| `MS_HN` (`aHN`) | `[0x172000, 0x190000)` (`122,880` B) | **`[0x17a000, 0x190000)` (`90,112` B)** | `87,904` B (`10,988 × 8`) | `lui` immediate `0x172` $\to$ `0x17a`; `hlS`/`markS` `hF : F.length ≤ 11264` (already `Lim.cap`!) |

*(Note: absorbing the unused `53,248`-byte gap `[0xdd3000, 0xde0000)` by raising `MS_TAB_END = srTabHi` from `0xdd3000` to `0xde0000` is also free in every option below: `ms` search tables live inside `signData` at `0xffe7f0 ≥ 0xde0000`, so `TabOK.tbo` and `Safe` in `src/Alias29SrOuter.lean:13` preserve `[0xde0000, 0xfcfb00)` unchanged.)*

---

### 2.1 Five Concrete Options to Fit `MS_ENT`, `MS_SB`, and `MS_TAB`

#### Option `W1a` — Per-Table `MS_SB` / `MS_TAB` Boundary Inside `[0x190000, 0xde0000)`
Because `ms_search` runs on **one tree at a time** and wipes `[MS_STATE, MS_TAB_END)` on every call, `HT3` (`k = 3`, needing `8.51` MB of buckets and `≤ 3.16` MB of entries) and the lower/FTS trees (`k ≠ 3`, needing `≤ 4.86` MB of entries and `≤ 0.48` MB of buckets at `bitsOf`, or `≤ 4.23` MB at `btWith 1 9`) can use two `MS_SB` positions inside `[0x190000, 0xde0000)`:
- **Lower & FTS tables (`k ∈ {0, 1, 2, 4, 5, 6}`):** `MS_ENT = [0x190000, 0x633000)` (`4,861,952` B $\ge 4,859,136$ B row-stride), `MS_SB = [0x633000, 0x65f000)` (`180,224` B), `MS_TAB = [0x65f000, 0xde0000)` (`7,868,416` B $\ge 4,465,664$ B).
- **Top tree (`k = 3`):** `MS_ENT = [0x190000, 0x58c000)` (`4,177,920` B $\ge 3,162,720$ B row-stride), `MS_SB = [0x58c000, 0x5b8000)` (`180,224` B), `MS_TAB = [0x5b8000, 0xde0000)` (`8,552,448` B $\ge 8,512,384$ B row-stride).
- **What changes:** `CODE_ms_twins` (`src/Alias29SrCall.lean:94-99`) replaces its hard-coded `lui a1, 0x58c` by loading `T.sb` from a spare header word of row `0` in `T.tb` (`ld a1, 32(s1)` or deriving `T.sb` from `T.few`/row `0`, `+1` instruction in `ms_twins`); `Tab` gains fields `entHi` (= `sb`) and `tabLo` (`sb + 0x2c000`); `TabOK.eb`, `TabOK.lb`, `TabOK.ub`, `RowP.e1/l0`, and `sort_geo` parameterize `srEntHi` / `srTabLo` by `T.entHi` / `T.tabLo`.
- **Cycle cost:** `+12,288` cycles once per `ms_search` call from `W-Pre`'s `MS_STATE_END = 0x138000` clear, plus `+1` cycle per `ms_twins` call (`≤ 2,000` cycles/tree).

#### Option `W1b` (Recommended Minimal-Proof Variant of `W1`) — Move Fixed `MS_SB` (`180,224` B) to Low RAM `[0x068000, 0x094000)` + Unified `[0x190000, 0xde0000)` Arena
Why does `MS_SB` force a global wall between `MS_ENT` and `MS_TAB` on `main`? **Only** because `MS_SB` was placed at `0x58c000` *between* `MS_ENT` and `MS_TAB` (`task 45`, `Alias29SrCall.lean:93-99`). A static instruction scan across all `3,322` words of `Sign.code` (`src/Alias29Images.lean`) confirms **`0` static load/store references anywhere in `[0x067840, 0x0a8000)`** (`264,128` bytes between the retry forbidden bitmasks ending at `0x067840` and ring `firstBuf = 0x0a8000`, `src/Alias29RingStable.lean:18`) and **`0` static load/store references in `[0x0c8040, 0x100000)`**:
- Place **`MS_SB` at one fixed constant `[0x068000, 0x094000)` (`180,224` B)** for **all** `7` tables (`Keygen` and `Sign` alike!).
- Then `[0x190000, 0xde0000)` (`12,910,592` B = `12.31 MiB`) is **one contiguous entry + bucket pool** with zero barrier in the middle! Each table `k` simply packs its entries from `0x190000` upward and its buckets below `0xde0000` downward (max combined `ENT + TAB` of any single tree is `HT3-823` row-stride: `3,162,720 + 8,512,384 = 11,675,104` B $\le 12,910,592$ B, leaving **`1,235,488` B = `1.18 MiB` of slack**!).
- **What changes (strictly simpler than `W1a`):**
  - `CODE_ms_twins` keeps a **single fixed `lui` immediate** (`0x58c` $\to$ `0x068`, **`0` extra instructions, `0` extra cycles**)!
  - `Tab` needs **no** `T.sb` register/memory load; in `TabOK`, `eb` checks `0x190000 ≤ T.eb i` and `lb`/`ub` check `T.ub i + 8·2^{bt} ≤ 0xde0000`, while `TabOK.sep` (`Own T i a → Own T j a → i = j`, proved per table `k` by `RowP` checking `max_eb_end(k) ≤ min_lb_start(k)`) **already** guarantees entry-vs-bucket disjointness!
  - `MsSpec3`, `MsUSpec`, `MsUFSpec`, and `Safe` (`Alias29SrOuter.lean:13`) add `(0x068000, 0x094000)` to their clobber list (disjoint from `Ring.guarded`, `Cells`, retry masks, ring buffers, and `SparseAt`).
- **Cycle cost:** `+0` cycles in `ms_twins` (`+12,288` cycles/call from `W-Pre` clear).

#### Option `W2` — Smaller Top-Tree (`HT3`) Root Bucket Bits (`19 → 18` Bits), Keeping One Global Static Boundary Inside `[0x110000, 0xde0000)`
In `HT3`, the two depth-1 children (`i = 2, 3`) allocate `2 × 8 × 2^{19} = 8,388,608` B (`98.7%` of all `MS_TAB`!). Reducing `HT3`'s root bucket bit-width from `19` to `18` cuts `HT3`'s `MS_TAB` in half from `8,500,384` B (`8,512,384` B row-stride) to **`4,306,080` B (`4,318,080` B row-stride)** — saving **`4,194,304` B (`4.00 MiB`)**:
- **Single fixed global map inside `[0x110000, 0xdd3000)` (even keeping `[0xdd3000, 0xde0000)` untouched!):**
  - `[0x110000, 0x190000)`: `W-Pre` (`MS_STATE..MS_HN`, `524,288` B),
  - `MS_ENT = [0x190000, 0x633000)` (`4,861,952` B $\ge 4,859,136$ B row-stride),
  - `MS_SB = [0x633000, 0x65f000)` (`180,224` B),
  - `MS_TAB = [0x65f000, 0xdd3000)` (`7,815,168` B $\ge 4,465,664$ B across all `7` trees, **`3,349,504` B = `3.19 MiB` slack**!).
- **Exact mathematical & collision cost of `b = 19 → 18` at the `HT3` root:**
  - Notice that in `ms_search` (`src/Alias29SrSpec.lean:152-160`, `src/Alias29SrShared.lean:169`), the bucket index `x = v mod 2^b` **is** the join predicate `agree b` (`ms_read` does not re-filter inside a bucket). Thus changing `tB 3 1` from `19` to `18` without changing `ms_read` changes the `HT3` root join modulus from $2^{19} = 524{,}288$ to $2^{18} = 262{,}144$:
    1. *Mathematical tree availability (`Uniform2752TopCaps.pair0`):* **Improves** (strictly easier to find `target = 1` root match! Expected root pairs over `7,183 × 7,183` double from $7183^2 / 2^{19} = \mathbf{98.41}$ to $7183^2 / 2^{18} = \mathbf{196.82}$, so `ckRoot_sound 18 7183 ... 140` and `100` hold with even larger margin; requires updating `524288` $\to$ `262144` in `Uniform2752TopCaps.pair0`, `Uniform2752TopScan.row`, and verifier/PK check ONLY if the verifier checks the root join bit-agreement — **check:** does the verifier check `agree 19` on the `HT3` root pair? Let's be careful: in `Uniform2752`, `HT3`'s root merge hashes `(left_root, right_root)` into the public key `pk` without requiring `left_root ≡ right_root (mod 2^{19})` on the verifier side, **or** if the `2,752` top-tree wire/PK specification fixes `19` bits, then `ms_read`/`u_offer` must instead use `18`-bit buckets with a `1`-bit check!).
    2. *Expected bucket-chain collisions & cycle delta:* Per child list of `7,183` entries, expected bucket occupancy rises from $7183 / 2^{19} = \mathbf{0.01370}$ to $7183 / 2^{18} = \mathbf{0.02740}$ entries/bucket (`+0.01370` extra chain steps per half-step read, or `+98.41` extra candidate pairs across the entire `7183 × 7183` product in Phase 2; in Phase 1 lazy search, `searchP` halts on the **first** root match after reading $\approx \sqrt{\pi \cdot 2^{18} / 4} \approx 453$ entries/side instead of $\approx 641$, **saving $\sim 376$ child entry evaluations on average**!). Even in worst-case `Alias29.Cycles.aux 3`, clearing `2 × 2^{18}` fewer buckets (`3` cycles/word in `m2_zt`) **saves `-786,432` cycles** on `onceAux` / `keygen`!
- **What changes in Lean:** `srEntHi := 0x633000`, `srTabLo := 0x65f000` (`Alias29SrShared.lean:38-41`, `Alias29SrSpec.lean:37-45`, `Alias29Cycles.memoryOK`), `BITS[3][0] : 19 → 18`, and `Uniform2752TopCaps.pair0` / `TopScan.row` (if modulus is `2^{18}`).

#### Option `W3` — Move `MS_STATE .. MS_SB` Into Free Low RAM (`< 0x100000`) + Absorb `[0xdd3000, 0xde0000)`: Single Static Global Boundary *Keeping* `19`-Bit `HT3`!
Can we keep a **single static global boundary** `srEntHi = srTabLo` **AND** keep `HT3`'s full `19`-bit root buckets (`8,512,384` B row-stride) **without** touching the layer-3 sparse cache? **Yes!** Once `SplitDecoder` replaces `unrank_wots`, the legacy WOTS DP region `[0x010000, 0x040000)` (`196,608` B) joins `[0x040000, 0x050000)` (`65,536` B), `[0x068000, 0x0a8000)` (`262,144` B), and `[0x0c9000, 0x0f1000)` (`163,840` B) to provide **`688,128` B of unused low RAM**:
- `MS_SA = [0x010000, 0x03c000)` (`180,224` B), `MS_STATE = [0x040000, 0x050000)` (`65,536` B),
- `MS_SB = [0x068000, 0x094000)` (`180,224` B), `MS_HL = [0x094000, 0x0a0000)` (`49,152` B),
- `MS_MARK = [0x0c9000, 0x0d5000)` (`49,152` B), `MS_ES = [0x0d5000, 0x0eb000)` (`90,112` B),
- `MS_HN = [0x110000, 0x126000)` (`90,112` B),
- **`MS_ENT = [0x126000, 0x5bb000)` (`4,804,608` B $\ge 4,801,536$ B)**,
- **`MS_TAB = [0x5bb000, 0xde0000)` (`8,540,160` B $\ge 8,512,384$ B row-stride `HT3-823` at `b = 19`!)**.
- **Tradeoff:** Zero per-table boundary and zero change to `HT3` `b = 19`, at the cost of splitting the first clearing loop (`MS_STATE`, `MS_HL`, `MS_MARK` are no longer contiguous, `+4` instructions in `ms_search` init) and removing `[0x010000, 0x040000)` from `StartupGuard` / `Safe.leaves`.

#### Option `W4` — Shrink the Layer-3 Sparse WOTS Cache (`[0xde0000, 0xfcfb00)`, `2,030,336` B)
In `src/Alias29TreeSparseTools.lean:39` and `src/Alias29TreeSparseCycle.lean:51`, `SparseAt.addr lf c k = 0xde0000 + 224·(22·lf + c) + 32·k` stores `7` `Node` checkpoints (`positions 0, 8, 16, 24, 32, 40, 42`) for `412 × 22 = 9,064` chains in `32`-byte slots (`2,030,336` B), even though `writeSlot` only writes **`24` bytes** (`[addr, addr + 24)`, `3` words for a `129`-bit `Node`) and checkpoint `k = 6` (`position 42`) is only read when a digit equals `42`:
- **`W4a` (`6 × 24 = 144` B/chain, positions `0, 8, 16, 24, 32, 40`, tight `24`-B `Node` packing):** Shrinks the cache from `2,030,336` B to **`1,305,216` B** (`[0xe91000, 0xfcfb00)`), **freeing `724,992` B** (`+53,248` B gap = `778,240` B added directly to `MS_TAB`!). That yields a **single global static boundary** (`MS_ENT = [0x190000, 0x633000)`, `MS_SB = [0x633000, 0x65f000)`, `MS_TAB = [0x65f000, 0xe91000)` = `8,593,408` B $\ge 8,512,384$ B) with **full `19`-bit `HT3` buckets and `0` extra hash calls** (worst-case `ht_open3` walk at digit `42` from checkpoint `40` is `2 ≤ 7` hashes, strictly within the `7`-hash/chain cap; `+3` ALU instructions in `SparseAt` address computation).
- **`W4b` (Stride `16`, `4 × 32 = 128` B/chain, positions `0, 16, 32, 42`):** Shrinks the cache to **`1,160,192` B** (`[0xeb4700, 0xfcfb00)`), freeing `870,144` B, at a cost of up to `+8 × 22 = +176` extra compression blocks (`+22,880` cycles) per `hs` attempt (`k ≤ 26` attempts $\implies \le +4,576$ blocks, `< 0.01%` of the $2^{36}$ cycle cap).

### 2.2 Side-by-Side Comparison of Search-Window Options

| Option | `HT3` `b=19` Kept? | Global Fixed `srEntHi`/`srTabLo`? | Low RAM / Cache Untouched? | `Sr` Code Words Changed | Lean Statements Changed | Cycle Delta per Attempt |
| :--- | :---: | :---: | :---: | :--- | :--- | ---: |
| **`W1a` (Per-table `MS_SB`/`MS_TAB`)** | Yes | No (`2` splits) | Yes | `+1` word (`ms_twins` load) + `6` `lui` (`W-Pre`) | `TabOK` (`T.entHi`, `T.tabLo`), `RowP`, `sort_geo`, `tip0 ≤ 1024` | `+12,288` cyc/tree (`W-Pre` clear) |
| **`W1b` (Recommended: `MS_SB` at `0x068000`)** | **Yes** | Per-table `eb < lb` inside `[0x190000, 0xde0000)` | Low gap `0x68000` used; cache untouched | **`0` added words** (`7` `lui` edits in place) | `sort_geo` (`MS_SB = 0x68000`), `TabOK.eb/lb/ub` bounds, `uMem`/`Safe` `+ (0x68000, 0x94000)`, `tip0 ≤ 1024` | **`+12,288` cyc/tree** (`0` extra in `ms_twins`) |
| **`W2` (`HT3` root `b = 19 → 18`)** | No (`b = 18`) | **Yes** (`0x633000` / `0x65f000`) | **Yes** | **`0` added words** (`8` `lui` edits in place) | `srEntHi`, `srTabLo`, `BITS[3][0]=18`, `TopCaps.pair0`, `tip0 ≤ 1024` | **`-786,432` cyc** on `HT3`; `+12,288` cyc/tree |
| **`W3` (`MS_STATE..MS_SB` in low RAM)** | Yes | **Yes** (`0x5bb000`) | Uses freed DP + low gaps | `+6` words (split clear loop) | `MS_*` bases, `StartupGuard` (drop DP guard), `Safe`, `tip0 ≤ 1024` | `+12,288` cyc/tree; `-42,005` cyc if DP build dropped |
| **`W4a` (`6 × 24` B packed layer-3 cache)** | Yes | **Yes** (`0x633000` / `0x65f000`) | Low RAM untouched; cache `0xe91000` | `+3` words in `open_pad` / `ht_open3` | `SparseAt.addr/bounds`, `Ring.guarded` (`0xe91000`), `srEntHi/Lo`, `tip0 ≤ 1024` | **`0` extra hashes**; `+12,288` cyc/tree |

---

## 3. Non-Power-of-Two Joins: Residue-Label Matching (`JoinLabelSteps`) in Place of `Sr.agree`

### 3.1 Complete Census of Non-Power-of-Two Joins Across All Candidate and FTS Trees

In `2,754`, every join modulus was $2^b$, so `Sr.agree b x y := x.toNat % 2^b == y.toNat % 2^b` (`src/Alias29SrSpec.lean:91`) and bucket indexing `inB b` (`src/Alias29SrShared.lean:169`) used one 1-cycle RV64 `AND` against mask $2^b - 1$ stored in table word `tN k d 3` (`src/Alias29SrLink.lean:10-24`).

In `2,752`, `Uniform2752.JoinLabel` (`src/JoinLabelWords.lean:51-99`, `src/JoinLabelSteps.lean:33-70`) extracts `(low w node).val % m` from a `129`-bit `Node` (`w ∈ {119, 120}` low Merkle bits, discarding high bit `128`) in **`6` instructions / `15` cycles** (`SLLI`, `SRLI` by `128 - w ∈ {9, 8}`, `REMU`, `MUL` by $2^{64} \bmod m < 256$, `ADD`, `REMU`). Across all seven trees, **`7` join levels (`91` join nodes total) have non-power-of-two modulus $m$**, while **`FTS` ($u \in \{16, 32, 64\}$) has zero**:

| Tree (`low` width $w$) | Heap Depth $d$ (Parent Indices) | Join Count | Child Width $n \to$ Output Cap $t$ | Modulus $m$ | Bucket Bits $b = \lceil\log_2 m\rceil$ ($2^b$ Buckets) | Weight $2^{64} \bmod m$ (`JoinLabel.Fits`) | Worst-Case Label Calls (`≤ 8 · count · n`) & Cycle Delta (`+14` cyc vs. `AND`) |
| :--- | :--- | ---: | :--- | ---: | ---: | ---: | ---: |
| **`HT0`** ($w = 120$*) | `d = 0` (`i = 1`, root) | `1` | `10,611 → 898,520` | **`124`** | `b = 7` (`128` buckets; `124..127` empty) | `16` (`< 256`) | `≤ 84,888` calls $\implies \mathbf{\le +1,188,432}$ cyc |
| **`HT1`** ($w = 119$) | `d = 0` (`i = 1`, root) | `1` | `9,270 → 1,090,041` | **`78`** | `b = 7` (`128` buckets; `78..127` empty) | `16` (`< 256`) | `≤ 74,160` calls $\implies \mathbf{\le +1,038,240}$ cyc |
| **`HT1`** ($w = 119$) | `d = 4` (`i ∈ 16..31`) | `16` | `344 → 627` | **`131`** | `b = 8` (`256` buckets; `131..255` empty) | `65` (`< 256`) | `≤ 44,032` calls $\implies \mathbf{\le +616,448}$ cyc |
| **`HT1`** ($w = 119$) | `d = 6` (`i ∈ 64..127`) | `64` | `81 → 140` | **`17`** | `b = 5` (`32` buckets; `17..31` empty) | `1` (`< 256`) | `≤ 41,472` calls $\implies \mathbf{\le +580,608}$ cyc |
| **`HT2`** ($w = 119$*) | `d = 0` (`i = 1`, root) | `1` | `10,988 → 1,328,199` | **`90`** | `b = 7` (`128` buckets; `90..127` empty) | `16` (`< 256`) | `≤ 87,904` calls $\implies \mathbf{\le +1,230,656}$ cyc |
| **`HT2`** ($w = 119$*) | `d = 4` (`i ∈ 16..31`) | `16` | `293 → 458` | **`120`** | `b = 7` (`128` buckets; `120..127` empty) | `16` (`< 256`) | `≤ 37,504` calls $\implies \mathbf{\le +525,056}$ cyc |
| **`HT3`** ($w = 120$) | `d = 3` (`i ∈ 8..15`) | `8` | `263 → 543` | **`56`** | `b = 6` (`64` buckets; `56..63` empty) | `16` (`< 256`) | `≤ 16,832` calls $\implies \mathbf{\le +235,648}$ cyc |
| **`FTS`** ($w = 120$) | *None (all moduli $2^b$)* | `0` | — | $2^6, 2^9, 2^9, 2^7$ | — | — | **`+0` cyc** |

*\* Width bit $w \in \{119, 120\}$: internal Merkle join digests in `VerifyPlan.candidate` (`src/Uniform2752VerifySegments.lean:41`, mask `6`, `LeafAnswer.width`: `[120, 119, 119, 120]` at layers `0..3`; check whether `merkleNodeOf` at internal `KIND_H_HT` tree nodes uses `119` or `120` low bits per tree — `JoinLabelExample.lean:46-52` proves `SLLI/SRLI` by `9` for $w = 119$ and `8` for $w = 120$, so `shift w = 128 - w` must match the exact internal `Node` bit-width of each tree).*

### 3.2 Exactly What Differs in Code, Tables, and Lean `Sr` Statements

Because $m \le 2^b$ for $b = \lceil \log_2 m \rceil$, **bucket tables remain power-of-two sized (`8 * 2^b` bytes per table, indexed by residue $x = \text{label}(v) \in [0, m) \subset [0, 2^b)$)**: buckets $x \in [m, 2^b)$ simply stay empty (`0`), so `tL`, `tU`, `m2_zt` bucket clearing, and power-of-two shift stride `i <<< w(d, 5)` **do not change at all**! What differs is solely **how bucket index $x$ is computed from an entry's 2-word value `(lo, hi)`** at the `3` bucket-indexing sites (`ms_link`, `ms_read`, and Phase-2 `m2_x`/`m2_y`):

1. **Table row encoding (`tN k d 3` in `msWords`, `src/Alias29SrTabs.lean:29-39`):**
   - On `main`, child row `d + 1` stores `w(d+1, 3) = 2^{bt} - 1` (`RowP.bits : tN k d 3 = 2 ^ tB k d - 1`).
   - For general modulus $m \ge 1$ (`1 ≤ m ≤ 2^{19}` and `2^{64} % m < 256` by `JoinLabel.Fits`), pack $(m,\; 2^{64} \bmod m,\; \text{shift } w)$ into `w(d+1, 3)` (e.g. bits `0..31` $= m$, bits `32..39` $= 2^{64} \bmod m$, bits `40..47` $= 128 - w \in \{8, 9\}$, or keep `w(d+1, 3) = m` and derive `2^{64} % m` or store it in high bits since `w(d+1, 3)` is a full 64-bit word!). At `m = 1` (`full` joins), `(low w v) % 1 = 0` falls straight into bucket `0` (`b = 0`, `2^0 = 1` bucket).
2. **RV64 search routines (`CODE_ms_link`, `CODE_ms_read`, and `m2_x` in `CODE_ms_search`):**
   - Where `main` loads `eb + 24·j` (`lo` word only) and executes `and x, lo, mask` (`1` cycle), the `2,752` routine also loads `eb + 24·j + 8` (`hi` word, `+1` `ld`) and executes `JoinLabel.Registers.run` (`6` instructions, `15` cycles; or branches past `REMU` when `m` is a power of two, though running the `6`-word sequence unconditionally on all joins costs at most `8 × ∑_{joins} cap × 15 ≈ 5.4M` cycles across all three lower trees combined — `< 0.6%` of `attemptAux = 991,986,495` cycles!).
3. **Lean definitions and theorems affected:**
   - `Sr.agree` (`src/Alias29SrSpec.lean:91`) & `Sr.inB` (`src/Alias29SrShared.lean:169`): parameterize by `(w m : Nat)` (or `label : Node → Nat`, `agree label x y := label x == label y` and `inB label es L x := L.filter fun j => label (es.getD j default).v == x`, with `Bkts` ranging over `x < 2 ^ bt` where `∀ v, label v < m ∧ m ≤ 2 ^ bt`).
   - `Tr.join` (`src/Alias29SrSpec.lean:49`): carries `(m b n : Nat)` (or `(m n : Nat)` with `b = bitsOf m`), matching `Uniform2752.Trees.Shape.join m child n` directly without `SignerTree`'s lossy `bitsOf` projection!
   - `Tab` & `TabOK.bt` (`src/Alias29SrShared.lean:69, 115`) & `RowP.bits` (`src/Alias29SrTabs.lean:38`): replace `w d 3 = 2^{bt} - 1` by `JoinLabel.Fits (T.mod i) ∧ T.mod i ≤ 2 ^ T.bt i` and packed `w d 3` decoding.
   - `Lnk.spec` (`src/Alias29SrLink.lean:98`), `read_specB` (`src/Alias29SrRead.lean:95`), and `xS` (`src/Alias29SrBatchX.lean:125`): discharge bucket index equality via `JoinLabel.Registers.run` (`src/JoinLabelSteps.lean:42`) in place of `bv_and_mask_toNat`, adding `+15` cycles per entry/read to `cEnt` (`130 → 146`) and `cHlf` (`110 → 126`) in `Alias29.Cycles.auxLevel`.

---

## 4. Main High-Memory Map (`sign` and `verify`): Decoder Tables Below `signData` (`[0xfe1300, 0xff6000)`)

### 4.1 Why Tables-Below (`[0xfe1300, 0xff6000)`) Is the Main Placement for Both `sign` and `verify`

In `2,754` (`src/Alias29Images.lean:22-25, 204-215`):
- `Sign.image.data = signData` (`40,960` B = `0xa000` B) loads at `[0xff6000, 0x1000000)`, placing `alphabet` at `0xffc000` (`16,760,832`), `ms` at `0xffe7f0`, and `ro` at `0xfffa70` (`16,775,792`, with internal constants at `+512 = 0xfffc70`, `+560 = 0xfffca0`, `+712 = 0xfffd38`).
- `Verify.image.data = verifyData` (`16,384` B = `0x4000` B) loads at `[0xffc000, 0x1000000)`, placing `alphabet` at the **exact same absolute address `0xffc000`** and `ro` at the **exact same absolute address `0xfffa70`** so `check_hmsg` and `decode_hmsg_fields` (`src/Alias29FieldReturn.lean:24-103`, `src/Alias29CallVerify.lean:27-57`) are **one shared machine-code block and one shared proof** across both images.

Placing `RankFront.data` (`85,248` B = `0x14d00` B) **below `0xff6000` at `[0xfe1300, 0xff6000)`** in **both** images preserves **every** existing `signData` and `verifyData` address:
$$\texttt{sg2752.data} \;=\; \texttt{RankFront.data} \mathbin{+\!\!+} \texttt{signData} \quad (85{,}248 + 40{,}960 = 126{,}208\text{ B} = \texttt{0x1ed00}\text{ B}),$$
$$\texttt{vf2752.data} \;=\; \texttt{RankFront.data} \mathbin{+\!\!+} \texttt{replicate } 24{,}576\ \texttt{0\#8} \mathbin{+\!\!+} \texttt{verifyData} \quad (85{,}248 + 24{,}576 + 16{,}384 = 126{,}208\text{ B} = \texttt{0x1ed00}\text{ B}).$$

Check the loader invariants (`src/InputLayout2752.lean:27-35`):
- **`dataBase sg2752 = dataBase vf2752 = 2^24 - 126,208 = 16,651,008 = 0xfe1300`** (`16`-byte aligned: `0xfe1300 % 16 = 0`).
- **Initial `sp` (`x2`):** `initialState` sets `x2 = dataBase = 0xfe1300` in **both** `.sign` and `.verify`.
  - In `.sign`, `ht_sign`'s frame is **`224` B** (`addi sp, sp, -224` in `Sign.code`), so `ht_sign (224 B) + ht_tree (112 B) + msU (192 B) = 528 B` — matching `Ring.Conditions.lower := 0xfcfb00 + 528` (`src/Alias29RingGuard.lean:27`) to the exact byte! With the `7`-word register save in `msU`'s existing `192`-byte frame (`x9` reloaded from `s0 + 16` after `SplitDecoder`), peak stack depth stays **`528` B** (`Conditions.lower` **unchanged**, `71,152` B of slack inside the `71,680`-byte stack `[0xfcfb00, 0xfe1300)`). With the `8`-word spill `[F - 64, F)` (`StackMS s 208`), peak stack depth is **`544` B** (`Conditions.lower = 0xfcfb00 + 544`, `+16` B, `71,136` B of slack). Updating `Mode.sp .sign` (`src/Alias29TreeCommon.lean:14`), `StartupInputs.X2` (`src/Uniform2752SignStartupGuard.lean:33`), `Ring.Conditions.upper` (`src/Alias29RingGuard.lean:28`), and `Ring.reserve` (`src/Alias29RingStable.lean:18`) from `0xff6000` to `0xfe1300` leaves **`+768` B more stack room** than the `-0x15000` shift.
  - In `.verify`, a static scan across all `1,843` words of `Verify.code` confirms **`0` static load/store accesses in `[0x040000, 0xffc000)`**, so `x2` starts at `0xfe1300` with **`> 15.6 MiB`** (`[0x040000, 0xfe1300)`) of free RAM and stack room.
- **Identical low 12 bits (`0x300`) in `RankFrontCode.setup`:** Because `0xfe1300` and `0xfeb300` share the low 12-bit offset `0x300`, **only one instruction word in the entire decoder changes** (`src/RankFrontCode.lean:22`: `0x00feb9b7` [`lui x19, 0xfeb`] $\to$ `0x00fe19b7` [`lui x19, 0xfe1`]; `0x30098993` [`addi x19, x19, 0x300`] is unchanged!).

---

### 4.2 Exact Decoder Definitions and Placement Theorems That Change (With File and Line Citations)

Across `RankFrontCode`, `RankFrontData`, `RankFrontLayout`, `RankFront`, `SplitDecoderRows`, `SplitDecoder`, and `SuffixBank*`, **nothing in `SuffixBankLayout`, `SuffixBankLoad`, `SuffixBankSplit`, or `SuffixBankData` changes** (`SuffixBankData.initial` at `src/SuffixBankData.lean:106-109` *already* accepts `(before after : List Byte)` with `vf.data = before ++ encode bank ++ after`!). The complete list of decoder edits is:

1. **Two address definitions in `src/RankFrontData.lean:17-18`:**
   - Line `17`: `def start : Nat := 0xfeb300` $\to$ `def start : Nat := 0xfe1300`
   - Line `18`: `def bank : Nat := 0xfeb900` $\to$ `def bank : Nat := 0xfe1900`
   *(Lines `19-21` `output := 0x4000`, `locator`, `desc`, and `Loaded.keep` at lines `70-76` need no address edits: in both `sign` and `verify`, `[0xfe1300, MEMORY_BYTES)` is read-only after startup, so `Loaded.keep`'s `start ≤ a.toNat → a.toNat < MEMORY_BYTES` premise continues to hold verbatim, as does `SplitDecoderRows.separated` at `src/SplitDecoderRows.lean:45-53`.)*
2. **One upper-immediate instruction word in `src/RankFrontCode.lean:22` (and doc comment line `7, 18`):**
   - Line `22`: `0x00feb9b7` $\to$ `0x00fe19b7` (`li x19, 0xfe1300`; `setupRun` `symRun` and `address`/`prepare` proofs are unchanged).
3. **The placement theorems assuming `RankFront.data` is at the end of `image.data` (`5` core statements + `RankFront.space`, restated with `after : List Byte`):**
   - **`RankFrontData.bytes` (`src/RankFrontData.lean:59-62`):**
     ```lean
     theorem bytes : data.length = 85248 ∧ start + data.length = 0xff6000 ∧
         start + data.length + 40960 = MEMORY_BYTES ∧ bank = start + controls.length
     ```
   - **`RankFrontLayout.budget` (`src/RankFrontLayout.lean:18-22`):**
     ```lean
     theorem budget (placement : im.data = before ++ data ++ after) :
         im.byteSize < MAX_PROGRAM_BYTES ↔
           4 * im.code.length + before.length + after.length < 963328
     ```
     *(At `before = []`, `after.length = 40960`: `4 * im.code.length < 922368`, leaving `> 908` KiB for code.)*
   - **`RankFrontLayout.base` (`src/RankFrontLayout.lean:24-29`):**
     ```lean
     theorem base (limit : im.byteSize < MAX_PROGRAM_BYTES)
         (placement : im.data = before ++ data ++ after)
         (tail : after.length = 40960) (align : before.length % 16 = 0) :
         dataBase im + before.length = start
     ```
   - **`RankFrontLayout.initial` (`src/RankFrontLayout.lean:49-75`, generalized from `.verify` to `p : Program` via `InputLayout2752.loaded` so it discharges BOTH `.sign` and `.verify`):**
     ```lean
     theorem initial (p : Program) (kg sg vf : Image) (input : Input size p)
         (limit : ((submission kg sg vf).image p).byteSize < MAX_PROGRAM_BYTES)
         (placement : ((submission kg sg vf).image p).data = before ++ data ++ after)
         (tail : after.length = 40960) (align : before.length % 16 = 0) :
         Loaded (initialState (submission kg sg vf) p input)
     ```
     *(Passes `after` in place of `[]` to `SuffixBank.initial` at line `59`.)*
   - **`RankFront.space` (`src/RankFront.lean:25-28`) & `SplitDecoder.space` (`src/SplitDecoder.lean:24-28`):**
     *(Note: `SplitDecoder` line `25` only uses `placement` inside `space` to count `image.byteSize`; `SplitDecoder.run` at line `109` takes `h : RankFront.Loaded s` and **never** requires `RankFront.data` to be last in memory!)*
     ```lean
     theorem RankFront.space (words : image.code = a ++ code ++ b)
         (placement : image.data = pre ++ data ++ post) :
         image.byteSize < MAX_PROGRAM_BYTES ↔
           4 * (a.length + b.length) + pre.length + post.length < 963148

     theorem SplitDecoder.space (words : image.code = a ++ code ++ b)
         (placement : image.data = pre ++ RankFront.data ++ post) :
         image.byteSize < MAX_PROGRAM_BYTES ↔
           4 * (a.length + b.length) + pre.length + post.length < 963036
     ```

---

### 4.3 Complete `16 MiB` Region Tables for `2,752` `Sign` and `Verify` (Disjointness Verified)

Incorporating every region decoded from `Sign.code` (`3,322` words) and `Verify.code` (`1,843` words) in the Third and Fourth Review Notes of [SignerMap2752.md](SignerMap2752.md) §§2–3:
- **Stack depth & register spill:** `ht_sign` (`224` B) $\to$ `ht_tree` (`112` B) $\to$ `msU` (`192` B with `7`-word save + `x9` reload, or `208` B with `8`-word `[F - 64, F)` spill `{x1, x8, x9, x18..x22}`, `x23 = U.y` in `OC2752`) uses **`528` B** (or **`544` B**) out of `71,680` B (`[0xfcfb00, 0xfe1300)`).
- **`pack_sig` `[0x3600, 0x3ff5)` vs. `RankFront.output` `[0x4000, 0x40b0)` check:** At `2,752`, `pack_sig`'s big-integer accumulator grows from `40` limbs (`[0x1800, 0x1940)`) to **`51` limbs (`408` B = `[0x1800, 0x1998)`, `104` B below `0x1a00`)** for the `3,221`-bit high tail, while its low-bit buffer at `0x3600` grows from `517` B (`[0x3600, 0x3808)`) to **`2,549` B (`[0x3600, 0x3ff5)`, or `319` `u64` words `[0x3600, 0x3ff8)`)** for the `18,795` low bits (`18,795 < 2,549 × 8 = 20,392`). Even spatially, `[0x3600, 0x3ff5)` stops **`11` bytes (`8` bytes `u64`-aligned)** below `RankFront.output = [0x4000, 0x40b0)`; temporally, their lifetimes are **strictly disjoint** because `RankFront.output` is written only during joint-search offers and immediately copied out to `ADDR_WOTS_DIGS = 0x1260` on a winning offer (`CopySpec`), long before `pack_sig` runs after all four layers succeed.
- *(Unlisted sub-gaps below `0x100000` are simply unallocated margins between regions; only `[0x067840, 0x0a8000)` and `[0x0c8040, 0x100000)` in `Sign.code` and `[0x040000, 0xffc000)` in `Verify.code` are relied upon as statically unreferenced in the options above.)*

#### A. Complete `2,752` Signer Memory Map (`35` Allocated Pairwise-Disjoint Regions in `[0x000000, 0x1000000)`)

| Address Range (hex) | Bytes | Region / Purpose | Status vs. `2,754` |
| :--- | ---: | :--- | :--- |
| `[0x000000, 0x000020)` | `32` | Secret key `sk` (`seed` at `0x10..0x20`, `InputLayout2752.lean:16`) | Unchanged |
| `[0x000020, 0x000030)` | `16` | Public-key input slot (zeroed in `.sign`) | Unchanged |
| `[0x000030, 0x000050)` | `32` | Message `msg` (`48..80`) | Unchanged |
| `[0x000050, 0x000b10)` | `2,752` | Output signature buffer (`80..2832`, `PackedStores2752.lean`) | `-3` B (`2,755 → 2,752`) |
| `[0x001000, 0x001060)` | `96` | `ADDR_HBUF` (`64` B) + `ADDR_HOUT` (`32` B) | Unchanged |
| `[0x001060, 0x0010a0)` | `64` | Per-attempt salt & per-layer state words (`0x1060..0x1098` in `Sign.code`) | Unchanged |
| `[0x0010a0, 0x0010e0)` | `64` | Layer quotients `q_0..q_3` stored by **`ht_sign`** (`hs_pre0` returns `q_0` in `a0`), or `c_0..c_3` in Codec A | Same address |
| `[0x0010e0, 0x001120)` | `64` | Accepted digest coordinates (`4320..4384`, `Fields.header`) | Unchanged |
| `[0x001260, 0x001310)` | `176` | `ADDR_WOTS_DIGS` (`22 × 8` B accepted WOTS digits, filled by `CopySpec`) | Unchanged |
| `[0x001360, 0x001380)` | `32` | `ADDR_AUTH0` (`4960`, current-layer Merkle node, **overwritten each layer pass `0..3`**) | Unchanged |
| `[0x001380, 0x0013b0)` | `48` | Startup `twoMarks` salt block (`4992..5040`) | Unchanged |
| `[0x001400, 0x001430)` | `48` | Unpacked `46` message digits (`[0x1400, 0x142f)`, `u64`-aligned, `Alias29FieldStore.lean:22`) | Unchanged |
| `[0x001440, 0x0015b0)` | `368` | Ring low scratch (`5184..5552`, `Alias29RingBoundary.lean:15`) | Unchanged |
| `[0x0015d0, 0x001780)` | `432` | WOTS chain/leaf fold buffer | Unchanged |
| `[0x001800, 0x001998)` | `408` | `pack_sig` big-integer accumulator (**`51` `u64` limbs** for `3,221`-bit tail; `[0x1800, 0x1940)` in `2,755`) | `+88` B (`40 → 51` limbs, `< 0x1a00`) |
| `[0x001a00, 0x001fc8)` | `1,480` | `ADDR_SMALL_DIGS` (`185` `u64` mixed-radix signature digits; `180` words = `0x1fa0` at `2,752`) | `-40` B used (`< 0x2000`) |
| `[0x002000, 0x0025d8)` | `1,496` | Ring capture slots (`8192..9688`) | Unchanged |
| `[0x0025e0, 0x0030a0)` | `2,752` | `86 × 32`-B FTS WOTS chain values (`Sign.code`) | Unchanged |
| `[0x0030a0, 0x003520)` | `1,152` | `36 × 32`-B hypertree/FTS authentication-path items (`Sign.code`) | Unchanged |
| `[0x003600, 0x003ff8)` | `2,552` | Leaf chain scratch (`720` B in search) + **`pack_sig` `2,549`-B low-bit buffer `[0x3600, 0x3ff5)` (`319` words)** | Grown from `0x38d0` (`8` B `< 0x4000`) |
| `[0x004000, 0x0040b0)` | `176` | **`RankFront.output` (`22 × 8` B `SplitDecoder` scratch; idle during leaf build & `pack_sig`)** | **Reused during offers** |
| `[0x0040b0, 0x0041a0)` | `240` | Remaining `coefs` `Lims` scratch (leaf generation only) | Unchanged |
| `[0x004900, 0x0049b8)` | `184` | `ADDR_UB` joint-search offer control & hash block (`UB + 96 = 0x4960` carry) | Unchanged |
| `[0x005c00, 0x006000)` | `1,024` | Top-tree group polynomial coefficients | Unchanged |
| `[0x006000, 0x006328)` | `808` | `coefBufB` & `100`-word polynomial copy target (`101` words in `Sign.code`) | Unchanged |
| `[0x006400, 0x006728)` | `808` | Layer-0/lower group polynomial coefficients | Unchanged |
| `[0x010000, 0x040000)` | `196,608` | Legacy WOTS DP region (unused once `SplitDecoder` active; reclaimable in `W3`) | Dead / reclaimable |
| `[0x050000, 0x060000)` | `65,536` | Top-tree `VTAt` (`0x50040..0x53380`) + `412` leaf `Cells` (`0x53380..0x60000`; startup `HT3-823` heap at `0x0f1000`) | `Cells` unchanged |
| `[0x060000, 0x067840)` | `30,784` | Retry forbidden bitmasks written by **`Startup` / `salt_tail`** (`Ring.guarded` across `ring_sign`) | Unchanged |
| `[0x068000, 0x094000)` | `180,224` | Fixed `MS_SB` merge-sort buffer under `W1b` (`0` static refs in `Sign.code`) | `W1b` `MS_SB` slot |
| `[0x0a8000, 0x0c8040)` | `131,136` | Ring double buffer (`0xa8000`, `0xb8020`) & FTS heap | Unchanged |
| `[0x0f1000, 0x110000)` | `126,976` | **Lower-tree heap (`≤ 992` tips × `128` B; also usable for `HT3-823` at startup; `0` static refs in `Sign.code`)** | Expanded downward from `0x100000` |
| `[0x110000, 0x190000)` | `524,288` | **`W-Pre` repacked `MS_STATE` (`64` KiB), `MS_HL`, `MS_MARK`, `MS_ES`, `MS_SA`, `MS_HN` (`90,112` B)** | Repacked in place |
| `[0x190000, 0xde0000)` | `12,910,592` | **`MS_ENT` + `MS_TAB` (+ `MS_SB` in `W1a`/`W2`/`W4a`) search arena** | Sized per Section 2 |
| `[0xde0000, 0xfcfb00)` | `2,030,336` | Layer-3 sparse WOTS chain cache (`0xe91000..0xfcfb00` if `W4a` `6×24` B used) | Unchanged (or `W4a`) |
| `[0xfcfb00, 0xfe1300)` | `71,680` | **Downward runtime stack (`sp_init = 0xfe1300`; peak `528` B [`7`-word save] or `544` B [`8`-word save])** | Ceiling `0xff6000 → 0xfe1300` |
| `[0xfe1300, 0xfe1900)` | `1,536` | **`RankFront.controls` (`4 × 32` B locators + `4 × 352` B descriptors)** | **New (`RankFront.start`)** |
| `[0xfe1900, 0xff6000)` | `83,712` | **`SuffixBank.encode tables` (`24 × 3,488` B)** | **New (`RankFront.bank`)** |
| `[0xff6000, 0x1000000)` | `40,960` | **`signData` (`lut` `0xff6000`, `alphabet` `0xffc000`, `ms` `0xffe7f0`, `ro` `0xfffa70`)** | **100% UNCHANGED** |

#### B. Complete `2,752` Verifier Memory Map (`19` Allocated Pairwise-Disjoint Regions in `[0x000000, 0x1000000)`)

| Address Range (hex) | Bytes | Region / Purpose | Status vs. `2,754` |
| :--- | ---: | :--- | :--- |
| `[0x000000, 0x000020)` | `32` | Clear secret-key slot (`OutsideInputs .verify`, `InputLayout2752.lean:22`) | Unchanged (`0`) |
| `[0x000020, 0x000030)` | `16` | Public key `pk` (`layout.publicKey = 32`, `VerifyStartInvariant.lean:16`) | Unchanged |
| `[0x000030, 0x000050)` | `32` | Message `msg` (`layout.message = 48`) | Unchanged |
| `[0x000050, 0x000b10)` | `2,752` | Input signature buffer (`layout.signature = 80..2832`) | `-3` B (`2,755 → 2,752`) |
| `[0x001000, 0x001060)` | `96` | `ADDR_HBUF` (`64` B) + `ADDR_HOUT` / `PackedAt` (`32` B, `Alias29PkPack.lean:39`) | Unchanged |
| `[0x001060, 0x0010e0)` | `128` | Top quotient, salt & leaf carry scratch (`0x1060..0x1098` in `Verify.code`) | Unchanged |
| `[0x0010e0, 0x001120)` | `64` | Accepted digest coordinates (`4320..4384`, `Alias29CallVerify.lean:22`) | Unchanged |
| `[0x001120, 0x001140)` | `32` | Unpacked salt/digest word (`0x1128` in `Verify.code`) | Unchanged |
| `[0x001260, 0x001310)` | `176` | `ADDR_WOTS_DIGS` (`22 × 8` B unpacked WOTS digits) | Unchanged |
| `[0x001360, 0x0013a0)` | `64` | Current layer node scratch (`0x1360..0x1380` in `Verify.code`) | Unchanged |
| `[0x001400, 0x001430)` | `48` | Unpacked `46` message digits (`[0x1400, 0x142f)`, `Alias29FieldStore.lean:22`) | Unchanged |
| `[0x001440, 0x001980)` | `1,344` | Verify ring, fold, and unpacker limb buffers (`0x1491..0x1800` in `Verify.code`) | Unchanged |
| `[0x001a00, 0x003900)` | `7,936` | Unpacked digits, chain values, auth paths & bit buffer (`0x1a00..0x37f8` in `Verify.code`) | Unchanged (`< 0x4000`) |
| `[0x004000, 0x0040b0)` | `176` | **`RankFront.output` (`22 × 8` B `SplitDecoder` output; disjoint from all verify scratch!)** | **New (`output`)** |
| `[0x010000, 0x040000)` | `196,608` | Legacy WOTS DP region (unused once `SplitDecoder` replaces `unrank_wots`) | Dead |
| `[0x040000, 0xfe1300)` | `16,388,864` | Unreferenced zeroed RAM (`0` static accesses in `Verify.code`) & downward verify stack (`sp_init = 0xfe1300`) | Ceiling `0xffc000 → 0xfe1300` |
| `[0xfe1300, 0xfe1900)` | `1,536` | **`RankFront.controls` (`RankFront.start = 0xfe1300`, shared address with `.sign`!)** | **New (`RankFront.start`)** |
| `[0xfe1900, 0xff6000)` | `83,712` | **`SuffixBank.encode tables` (`RankFront.bank = 0xfe1900`, shared address with `.sign`!)** | **New (`RankFront.bank`)** |
| `[0xff6000, 0xffc000)` | `24,576` | **`0x6000`-byte zero padding aligning `verifyData` to `0xffc000`** | **New (`+24` KiB image pad)** |
| `[0xffc000, 0x1000000)` | `16,384` | **`verifyData` (`alphabet` `0xffc000`, `4,736` B pad, `ro` `0xfffa70`)** | **100% UNCHANGED** |

---

### 4.4 Side-by-Side Cost Table: Tables-Below (`[0xfe1300, 0xff6000)`) vs. Sign-Data-Shifted (`[0xfeb300, 0x1000000)`)

| Cost Dimension | Sign Data Moved Down (`Δ = -0x15000`, `RankFront` at `0xfeb300`) | **Tables Below (`RankFront` at `0xfe1300`, Main Map)** |
| :--- | :--- | :--- |
| **`signData` addresses (`lut`, `alphabet`, `ms`, `ro`, `+512/+560/+712`)** | All move by `-0x15000` (`~204` lines across `~54` files + packed `lui` words) | **Unchanged (`0` lines, `0` instruction words)** |
| **Shared `check_hmsg` & `decode_hmsg_fields` (`Alias29Field*`, `CallVerify`)** | **Splits into two routines/proofs** (`sign` at `0xfe7000/0xfeaa70` vs `verify` at `0xffc000/0xfffa70`, `119` lines in `13` shared files) | **Stays ONE shared routine and ONE shared proof (`0` lines)** |
| **Verify image collision with `[0xffc000, 2^24)`** | **Collides** (`0xfeb300..2^24` overwrites `verifyData`; verify must also relocate!) | **Solved with `0` address changes** (`tables ++ 0x6000 pad ++ verifyData`, `~134` KiB `< 1` MiB) |
| **Stack & frame ceiling literals (`Mode.sp`, `Conditions.upper`, `StackMS`, `TabOK.F`)** | Change `0xff6000 → 0xfe1000` (`~22` files, `~45` lines) | Change `0xff6000 → 0xfe1300` (`~22` files, `~45` lines) |
| **Decoder (`RankFront*` / `SplitDecoder`) edits** | `0` lines in `.sign`, but breaks `.verify` | **`2` defs (`start`, `bank`), `1` `lui` word (`0x00fe19b7`), `6` placement theorems restated with `after`** |
| **Signer stack room above `0xfcfb00`** | `70,912` B (`70,384` B above `Conditions.lower`) | **`71,680` B (`71,152` B above `Conditions.lower`, `+768` B more)** |

---

### 4.5 Codec A vs. Codec B: Local Signer Churn vs. Honest-Retry `FootAvoidsFailedOff` (`eK`)

Because the per-tree search contracts (`MsUSpec`, `MsUFSpec`, `CarryPath.signer_probability`) treat the layer carry `cr < carryT l` as a free parameter and the `2,752` verifier pieces extract `cr` without rebuilding sibling leaves from quotient + carry, **Codec A and Codec B pull in opposite directions on local signer churn versus the honest-retry independence proof (`Uniform2752FreshFromQuotes2`)**:

| Criterion | **Codec A** (Whole `S_0..S_3` at `140..143`; `4` Carries Folded Into `Q_top` at `139`; `+0.02303` bits spare) | **Codec B** (`Q_top` Whole at `139` [`low = 2^62`]; `q_l = ⌊S_l / CT_l⌋` at `140..143` [`low = 2^{101,100,100,101}`]; `+0.02112` bits spare) |
| :--- | :--- | :--- |
| **Attempt-start `Q_top` code** | **`+28` words** (`4` sequential `divmod_128_64` calls splitting `Q_top` by `CT_0..CT_3`, storing `c_0..c_3` and `q_{139}`) | **`0` words changed** (`Q_top` kept whole) |
| **`hs_pre0` (`src/Alias29PreWork.lean`, proved!)** | **`~10` words changed** (remove `divmod_128_64` on `S_0`; load pre-split `c_0` into `UB + 96`) + **restate `q5_run`, `q6_run`, `Pre.work`, `Prepared.ub`, and ring `UBFAt` link** | **`0` words changed & `0` Lean lines changed!** (`CT_0 = 54,398`, `RO_MS`, and `RODATA_LO` are **identical** to `2,754` under Tables-Below; `hs_pre0` stores `S_0 % CT_0` at `UB + 96` and returns `q_0` in `a0`) |
| **`ht_sign` (`layers 0..3`, unproved `980` B, `224`-B frame)** | **`~24` words changed** (skip `q_0` store from `a0` and `3` `divmod_128_64` calls on `S_1..S_3`; load `c_1..c_3` into `UB + 96`) | **`0` words changed!** (`ht_sign` already stores `q_0` from `a0` and `q_1..q_3` at `0x10a0 + 16·l` and `S_l % CT_l` at `UB + 96`) |
| **`pack_sig` (`[0x1800, 0x1998)` `51` limbs, `[0x3600, 0x3ff5)` `2,549` B)** | Byte-aligned `116 = 14.5`-byte low fields for `S_0..S_3`, `0` low bits for `139` (`~20` simpler bit-pack words) | Shifts `62, 101, 100, 100, 101` low bits across fields `139..143` (`~30` bit-pack words inside `pack_sig`) |
| **Verifier leaf / top check** | Uses whole `S_l` directly (`PackedFields2752` `116`-bit whole-leaf layout); `1` mixed-radix `Q_top` rebuild at top | `4` single-word `S_l = q_l · CT_l + c_l` (`mul + add`, `~12` words / `16` cyc) |
| **Total signer code touched outside `pack_sig`** | **`~62` instruction words across `3` routines + `1` proved Lean module (`Alias29PreWork` + ring link)** | **`0` instruction words outside `pack_sig` + `0` proved signer Lean modules!** |
| **Honest-retry `FootAvoidsFailedOff` (`src/Uniform2752FreshFromQuotes2.lean:36-42`) & `eK` budget (`HonestTopBudget`)** | **CLEAN (`base = base_key`, zero leaf rows in `base`):** `c_0..c_3` come from $Q_{\text{top}}$ (`base_key` + `salt`), so `.first` (`HT0`) hashes **zero** `HT1`/`HT2` leaves and `.second` (`HT1`) hashes **zero** `HT2` leaves; `FootAvoidsFailedOff` holds with `base = base_key` and **zero `B_leaf` charge to `eK`**! | **BLOCKS `base = base_key`:** `.first` (`HT0`) needs `carry_1 = S_1 mod CT_1` from the candidate `HT1` leaf group *before* `HT0` runs, so `HT0` failure (`excludes (_, .first) = False`) has already read `HT1` leaves — forcing shared `HT1`/`HT2` leaves into `base`, where $B_{\text{leaf}}^{(1,2)} \approx 2^{-95.47}$ exceeds `HonestTopBudget.top_search_room` (`eK`)! |

**Recommendation:** Although **Codec B** touches `0` signer words outside `pack_sig` locally, **Codec A is strongly preferred globally** unless `FootAvoidsFailedOff` is refactored to track per-tree carries outside `base`: Codec A aligns with `PackedFields2752`, costs only `~62` words + a mechanical restatement of `Alias29PreWork`, and makes `FootAvoidsFailedOff` hold with **`base = base_key` (`0` leaf rows in `base`, `0` leaf-collision charge against `eK`)**.

---

## Lead's notes on first reading (25 December)

1. **Section 0.3 conflicts with what is proved on main and has to be resolved before anything else here is used.** The note concludes that a 2,752-byte signature cannot carry the 422-nonce few-time search and must use a 5-nonce tree, because the few-time nonce field must have radix 5 for the total to fit 22,016 bits. But the layer-0 work on main (the tight count, `fts2752_is_tr`, the owner row chain) is about the tree with 422-entry tips, and a theorem there identifies that tree as the candidate's layer-0 shape. The files this note cites as "certifying the 5-nonce profile for 2,752" are those same files, which do not do that. Either the wire layout's radix-5 field is not the tip nonce of that tree (then the note's reading of the field is wrong), or the candidate's wire layout and its search tree disagree (then one of them changes, and the layer-0 chain may be about the wrong tree). This is an open question for a second reader, not a conclusion.
2. **Section 4.5's preference for Codec A rests on a claim about what a failed first stage has read.** An independent read of the existing model (see [HonestSide2752Dependencies.md](HonestSide2752Dependencies.md), "What a place's run reads") finds that there the carry is the sibling leaf of the next layer's tree, so stages do read upper-tree leaf material; and that the disjointness hypotheses are not the right route anyway, the averaged bound being discharged from "every carry residue has the same accepted mass". Under that route the argument against Codec B (shared leaves forced into the base) may not apply. The two readings need to be reconciled before a codec is chosen.
3. **Section 0.2 is a computed number (+16.3 to +17.0 μG) from the worker's own scripts**, with no second computation.
4. **Section 2's recommended option moves one buffer into low memory on the strength of a static scan** that found no load or store with a static address there; computed addresses are not covered by such a scan, and the image scanned is the existing one, not a 2,752 image, which does not exist.
5. Sections 1 and 3 (region sizes per tree, the seven non-power-of-two join levels) and the tables-below map of Section 4.1 to 4.4 are the parts most directly usable for an image design; the map incorporates the corrections from the third and fourth review notes on the earlier page.
6. **Update on note 1 (same day, one auditor reading main, hand arithmetic).** The reading of the field is right: radix 5 is the tip nonce of the priced profile tree, as in the 2,754 image, and the 422-way index of the other tree was a transmitted digit on the 2,755 wire. The files cited in Section 0.3 still do not certify the profile for 2,752; they are about the 422-tip tree. The consequence is the second alternative of note 1: the layer-0 chain on main is about a tree the 2,752 wire does not carry. Two further reads (from the existing image, and by the note's writer) are pending.
7. **The writer's reconciliation (26 December, its own scripts).** On note 1: the citations in Section 0.3 are corrected (the files named are about the 422-tip tree; the priced tree is defined in the 2,754 owner, search, shortage, calls and image-size files). Over the full 180-field product, carrying the 422-tip tree instead of the priced tree multiplies the product by 337.6, i.e. +8.399 bits (6.399 for the tip, 1 each for the owner and root fields), giving 22,024.38 bits = 2,754 bytes; no re-split of other fields can absorb it (all splits together waste 0.00004 bits, and even the rational lower bound is 22,024.33 bits). On note 2: under the averaged route the objection to Codec B in Section 4.5 does not survive; both codecs keep the base at the key's own queries, so Codec B (no signer change outside the packer) is preferred again. Neither has a second reader yet.

