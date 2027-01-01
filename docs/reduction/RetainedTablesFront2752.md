# Closing `Recorded.Tables.front` (`3.2.3.1`) and assembling `Recorded.Tables` on Route `S2` at 2,752 bytes

Base revision: `origin/main` at `0381d0da68`.
Companion supplier-costing note: `docs/reduction/HeavyRetainedCompression2752.md` on `bramcohen/carbon-3-heavy-retained` (`c1373dcd8069515b46eeec66aabd14f2cd9fd0ba`), Route **`S2`**.
Replay check: `python3 -I -B tools/replay_notes.py RetainedTablesFront2752` (`docs/reduction/scripts/RetainedTablesFront2752.py`).

---

## 1. Exact target obligation and supplier context (`Route S2`)

On the `w11 + Astra W23` standalone `(1, 29)` overlay (`2c1b0c3c05` `w11-physical-supplier` + `8f0409550a` `astra-w23-rate-share` + `c1b519f4ad` `astra-w23-retained-transport` + `2a54a2d0dd` `astra-w20-selection` + `0572f3b2e8` `astra-w23-front-buckets` + `bc980c847d` `NineBins` + `d94caa134b` `ThreeColumns` + `0f0858b95d` `FirstBook`), the exclusive `(1, 29)` closure over `core + 50-cell` already measures **`2,445,163` B across `772` modules** (down from `29,438,807` B across `819` modules: **`-26,993,644` B = `-26.99` MB measured**).

In `2c1b0c3c05:src/Uniform2752RetainedWireBounds.lean` (`lines 16–46`), both `(1, 29)` row theorems `first_bound_of_tables` and `middle_bound_of_tables` reduce to a single record `(h : Recorded.Tables)`:

```lean
structure Tables : Prop where
  front : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → Tariff.Board.frontCheck e j b
  middle : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → ∀ s, j < s → s < 36 → Selection e j b s
  transport : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → Tariff.Board.TransportSpec e j b
```

Two of the three fields are already closed at Stage 5 on the overlay:

* `Tables.middle` is supplied by `Recorded.selection_all` (`2a54a2d0dd:src/Uniform2752RetainedSelectionAll.lean:17`, after reordering `(e, j, b, he, hj, hb)` to `(e, he, j, hj, b, hb)`);
* `Tables.transport` is supplied by `Tariff.Board.transportSpec_all` (`c1b519f4ad:src/Uniform2752RetainedTransportAll.lean:16`, same binder swap).

The sole remaining open premise on Route `S2` is **`Tables.front` (`3.2.3.1`)**, where `Tariff.Board.frontCheck` (`2c1b0c3c05:src/Uniform2752LargeFirstReadWireConcrete.lean:20`) is:

```lean
def frontCheck (e j : ℕ) (b : Bool) : Prop :=
  ∀ i : Fin 7,
    (upperRef 29 (Recorded.firstRate e j b) (5 - j) b Q29.K).getD i.val 0 ≤
      (Recorded.price e j b).front i
```

Here:
* `MiddleBand.endpoints false (FirstCover.fourth 1 29) = {1, 2, 3, 4, 5, 8, 13, 20, 33}` (`9` endpoints);
* `FirstCover.supported 1 j b` (`Uniform2752LargeFirstTotals.lean:30`) is `b = true → 6 ≤ j + 2`, i.e. `j ≥ 4` when `b = true` (`9 × 32 = 288` triples) and unrestricted `j < 36` when `b = false` (`9 × 36 = 324` triples), giving **`288 + 324 = 612` supported `(e, j, b)` triples** (`612 × 7 = 4,284` natural inequalities);
* `Recorded.price e j b = (Recorded.rates e j b).tariff` (`8f0409550a:src/Uniform2752RetainedConcrete.lean` and `Uniform2752RetainedRankPacking.lean:2999`), so `(Recorded.price e j b).front i` is definitionally `Raw.front (Recorded.rates e j b) i = Raw.read (Recorded.rates e j b).fronts 225 i.val`.

---

## 2. Part 1 — Optimal `220`-bit splits: full `420`-entry (`796`-split) grid vs queried `266`-entry (`519`-split) `front0..58` subset

### 2.1 Separating main and extra height sums without loss (`split_ok` and `split_sieve`)

For `b = false`, `upperRef 29 r (5 - j) false Q29.K` (`Uniform2752InteriorBandSieveUpperRef.lean:121–125`) unfolds to `(sieveRef 29 r Q29.K).getD (min (5 - j) 2) []`, where for `first := min (5 - j) 2 < 3` and `z := i.val < 7`:

$$((\mathrm{sieveRef}\;29\;r\;Q29.K).\mathrm{getD}\;\mathrm{first}\;[]).\mathrm{getD}\;z\;0 = \max_{0 \le h \le 7} \sum_{f = \mathrm{first}}^{2} \mathrm{HRef}\;29\;r\;(\mathrm{capsOf}\;29\;Q29.K)\;h\;(7f + z).$$

In `Uniform2752LargeFirstBook29.lean` (`0f0858b95d:L23`), `Q29.K := bookCaps 29 cap29 u d` is computable and satisfies `capsOf 29 Q29.K = [289, 405, 637, 1101, 2029] = caps29` (`caps29_eq`, verified by `decide +kernel`). Writing

$$\mathrm{extraCol}\;r\;h\;\mathrm{col} := \sum_{m=0}^{5} \mathrm{ceildiv}\!\left(\mathrm{extraRef}\;29\;r\;\mathrm{caps29}\;m\;h\;\mathrm{col},\; \mathrm{FAR} \cdot \mathrm{NEAR} \cdot 26^m\right),$$

$$M(r, \mathrm{first}, z, h) := \sum_{f=\mathrm{first}}^{2} \mathrm{mainH}\;29\;r\;\mathrm{caps29}\;h\;(7f + z), \qquad E(r, \mathrm{first}, z, h) := \sum_{f=\mathrm{first}}^{2} \mathrm{extraCol}\;r\;h\;(7f + z),$$

linearity of finite sums over `f ∈ {0, 1, 2}` gives the exact identity

$$\forall h < 8,\quad \mathrm{suffix}\;\mathrm{first}\;z\;(\mathrm{HRef}\;29\;r\;(\mathrm{capsOf}\;29\;Q29.K))\;h = M(r, \mathrm{first}, z, h) + E(r, \mathrm{first}, z, h),$$

discharging the `fee` hypothesis of `Uniform2752FrontSplit.split_sieve` (`0572f3b2e8:src/Uniform2752FrontSplit.lean:38–49`).

Across the `20` `b = false` rates `rates20 = [30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 50, 52, 53, 63, 65, 66]` and `21` `(first, z)` pairs (`420` entries), naive triangle splitting $\max_h M(h) + \max_h E(h) \le B$ **fails on `306` of the `420` entries**. Instead, `Uniform2752FrontSplit.split_ok` (`FrontSplit.lean:16–32`) certifies $\max_{h < 8} (M(h) + E(h)) \le B$ via a list $L : \mathrm{List}\;(\mathrm{Nat} \times \mathrm{Nat})$ of `(8-bit height mask μ, integer cut x)` pairs checking:

1. `covers L = true`: every $h \in \{0..7\}$ has at least one $(\mu, x) \in L$ with $\mu.\mathrm{testBit}\;h = \mathrm{true}$;
2. `testSide L (fun h x => decide (M h ≤ x)) = true` (evaluated solely on the `mainH` side);
3. `testSide L (fun h x => decide (x + E h ≤ B)) = true` (evaluated solely on the `extraRef` side, avoiding truncated natural subtraction even when $B = 0$).

**Greedy minimality (`FrontSplit2752.md`):** While uncovered heights $U \subseteq \{0..7\}$ remain, select $h_p \in \arg\min_{h \in U} (B - E(h))$, set $x_p := B - E(h_p)$ (`≥ M(h_p)` since $M(h_p) + E(h_p) \le B$), cover $K_p := \{h \in U \mid M(h) \le x_p\}$ (`h_p ∈ K_p`, and for every $h \in K_p$, $x_p + E(h) \le x_p + (B - x_p) = B$ by choice of $h_p$), and update $U \leftarrow U \setminus K_p$. Every surviving $h \in U \setminus K_p$ satisfies $M(h) > x_p = B - E(h_p)$, so the chosen pivot intervals $\{[M(h_p), B - E(h_p)]\}$ are pairwise disjoint; hence no valid cover of $\{0..7\}$ can use fewer cuts.

### 2.2 Exact figures and the `59`-front (`38 + 21`) bijection with `RetainedArithmetic`

Inspecting and directly parsing `8f0409550a:src/Uniform2752RetainedArithmetic.lean` (`lines 402–505`: `readFront`, `frontSlot`, `front0..front58`, `rates1..rates33`) and `8f0409550a:src/Uniform2752RetainedDated.lean` (`lines 17–95`: `readDate`, `decodeDate`, `prices1..prices33`, `firstRate`) against all `612` supported `(e, j, b)` cases reveals an exact structural bijection (verified with `0` mismatches by `RetainedTablesFront2752.py`):

* Across all `9` endpoints `e ∈ [1, 2, 3, 4, 5, 8, 13, 20, 33]` and `68` per-endpoint rows (`4` `j < 4` rows with `b = false` + `32 × 2 = 64` `4 ≤ j < 36` rows), `Uniform2752RetainedArithmetic` already defines **public constants `front0 .. front58 : ℕ`** (`59` distinct 7-lane 225-bit packed words, materialized via `eval% readFront ...`).
* Enumerating `(e, i68)` in order of first appearance partitions `front0 .. front58` **1-to-1 (`59 / 59` bit-identical match)** into:
  * **`38` `b = false` front constants**, corresponding 1-to-1 to the **`38` distinct `(firstRate e j false, min (5 - j) 2)` pairs** actually reached out of `20 × 3 = 60` (`19` rates at `first = 0` [`j ≥ 5`], `9` rates at `first = 1` [`j = 4`], and `10` rates at `first = 2` [`j ≤ 3`]); and
  * **`21` `b = true` front constants**, corresponding 1-to-1 to the **`21` distinct `(firstRate e j true, 5 - j)` pairs** reached across `4 ≤ j < 36`.
* Every one of the `612 × 7 = 4,284` inequalities holds with **exact equality** (`2,016 / 2,016` at `b = true`, `2,268 / 2,268` at `b = false`).

Consequently, we measure **both** certificate scopes explicitly (both decoded via `Alias29.Streams.decode` from `c1b519f4ad:src/ImageStreamCodec2752.lean`, which is already in the `S2 + W23` closure at `0` incremental decoder bytes, as well as raw hex):

| Split Certificate Scope | Entries `(r, first, z)` | Split Count Distribution `(1, 2, 3, 4)` | Total `220`-bit Splits (max cut bits) | Raw Binary Payload (`1` count B + `28` B/split) | **Measured `ImageStreamCodec2752` String Bytes** | Measured Packed Hex Chars | Extra `rowL` Target Bytes Needed |
|---|---:|---|---:|---:|---:|---:|---:|
| **Variant A (Queried `38` `b = false` fronts, recommended for `S2`)** | **`266`** (`38 × 7`) | `64 × 1`, `153 × 2`, `47 × 3`, `2 × 4` | **`519`** (`212` bits) | `14,798` B (`266 + 519 × 28`) | **`17,453` B** (measured) | `28,724` B (measured) | **`0` B** (`B = Raw.read front_k 225 z` already public in `RetainedArithmetic`) |
| **Variant B (Full `20 × 21` `sieveRef` matrix, `FrontSplit2752`)** | **`420`** (`60 × 7`) | `114 × 1`, `239 × 2`, `64 × 3`, `3 × 4` | **`796`** (`212` bits, SHA `1e8641a1…`) | `22,708` B (`420 + 796 × 28`) | **`26,165` B** (`+ 4,260` B for `154` unqueried `rowL` targets = **`30,425` B** measured) | `44,026` B (`+ 8,316` B targets = `52,342` B) | **`4,260` B** stream (`154 × 27` B unqueried targets) |

---

## 3. Part 2 — The `20`-rate `main_total` and rate-independent `routedMenu` checks

### 3.1 Main side (`Uniform2752FrontTotal.main_total` across `r ∈ rates20`)

On `0572f3b2e8:src/Uniform2752FrontTotal.lean` (`lines 38–53`), `main_total` already proves:

```lean
theorem main_total (r : Nat)
    (safe : ∀ i < 30, partialW 0 29 r caps29 i < 2^320)
    (h c : Nat) (hh : h < 8) (hc : c < 21) :
    mainH 29 r caps29 h c = fieldAt 320 (finalWord r) (21 * h + c)
```

* **Verified 320-bit headroom (`RetainedTablesFront2752.py`):** Across all `20 × 30 = 600` `(r, i)` pairs, $\max_{r, i} \mathrm{partialW}\;0\;29\;r\;\mathrm{caps29}\;i$ is **`276` bits** (`44` bits below `2^320`) and $\max \mathrm{mainH}$ is **`211` bits** (`109` bits below `2^320`; `FrontTotal.term_room` and `total_room` hold unconditionally without any extra `termP` premise). Every greedy split cut satisfies $\mathrm{cut} < 2^{216}$ (`\max \mathrm{cut} = 212` bits, fitting in `27` little-endian bytes).
* **Single `finalWord r` evaluation per rate:** To prevent Lean's kernel from recomputing `finalWord r` (`30` `partialW 320` walks over `BinsData0..33` + `MinimalTable0..6`) for each `(first, z, h)` query, pass `W := finalWord r` as an evaluated `Nat` argument to one per-rate boolean checker:

  ```lean
  def mainSuffixAt (W first z h : Nat) : Nat :=
    ((List.range 3).map fun f =>
      if first ≤ f then fieldAt 320 W (21 * h + 7 * f + z) else 0).sum

  def checkMainRate (W : Nat) (entries : List (Nat × Nat × Splits)) : Bool :=
    entries.all fun (first, z, L) =>
      covers L && testSide L (fun h x => decide (mainSuffixAt W first z h ≤ x))
  ```

  For each `r ∈ rates20`, two kernel checks run:
  1. `safe_r : (List.range 30).all (fun i => decide (partialW 0 29 r caps29 i < 2^320)) = true := by decide +kernel` (`30` `partialW 0` walks);
  2. `main_ok_r : checkMainRate (finalWord r) (splitsFor r) = true := by decide +kernel` (`30` `partialW 320` walks).
  By `main_total r`, `mainSuffixAt (finalWord r) first z h = M(r, first, z, h)` for all `first < 3, z < 7, h < 8`.

### 3.2 Extra side (`routed` + `FrontMenu.addRow` + `eval%` rate-independent menu table)

On `0572f3b2e8:src/Uniform2752FrontRoute.lean` (`line 51`), `extra_routed` proves:

$$\mathrm{extraRef}\;29\;r\;\mathrm{caps29}\;m\;h\;\mathrm{col} = \mathrm{routed}\;(\mathrm{rawG}\;29\;r\;\mathrm{caps29}\;m\;h)\;14\;((\mathrm{stream}\;\mathrm{col}).\mathrm{map}\;(\mathrm{tag}\;\mathrm{code})).$$

**Avoiding `960×` duplicate routing:** Calling `routed (rawG 29 r caps29 m h) 14 ((stream col).map (tag code))` directly inside each `(r, col, m, h)` check would filter `candidates` (`42,806` paths) `420` times and partition `352,211` `(BinKey × Profile)` records `20 × 6 × 8 = 960` times (`338,122,560` record visits).

Instead, observe that `rawG 29 r caps29 m h k P` (`FrontStream.lean:45`) depends on `(k, P)` **only** through `(m = k.2.1.length, col = k.2.2.2.1, w = k.2.2.2.2 * k.2.2.1)` and the **rate- and height-independent** menu

$$\mathrm{rawMenu}\;\mathrm{caps}\;E\;k := \mathrm{dedup}\!\left(((E.\mathrm{filter}\;(\cdot.1 == k)).\mathrm{map}\;\mathrm{Prod.snd}).\mathrm{map}\;(\lambda x \Rightarrow (x.1, x.2.1, \mathrm{mandatory}\;\mathrm{caps}\;x.2.2.2\;x.2.2.1))\right).$$

Defining the tree-merged menu collector over `FrontRoute.scatter` and `FrontMenu.addRow : Row → List Row → List Row` (`Uniform2752FrontMenu.lean:12–15`, using explicit `List.foldr FrontMenu.addRow init xs` since `List.foldr` takes the accumulator `init` before the input list `xs`):

```lean
def leafMenu (caps : List Nat) (m : Nat) (E : List (BinKey × Profile)) : List FrontMenu.Row :=
  List.foldr FrontMenu.addRow [] (((keysOf E).filter fun k => k.2.1.length == m).map fun k =>
    (rawMenu caps E k, k.2.2.2.2 * k.2.2.1))

def routedMenu (caps : List Nat) (m : Nat) :
    Nat → List (Nat × BinKey × Profile) → List FrontMenu.Row
  | 0, es => leafMenu caps m (es.map Prod.snd)
  | _ + 1, [] => []
  | n + 1, e :: es =>
      let out := scatter n (e :: es)
      List.foldr FrontMenu.addRow (routedMenu caps m n out.2) (routedMenu caps m n out.1)
```

induction on `A := routedMenu caps m n out.1` using `FrontMenu.add_total` (`FrontMenu.lean:21`) gives `total f (List.foldr addRow B A) = total f A + total f B` for **every** `f : Menu → Nat`, and induction on tree depth `n` together with `FrontMenu.gather_total`, `mxOf_congr`, and `extra_routed` proves simultaneously for **all** `r, col, m, h`:

$$\mathrm{extraRef}\;29\;r\;\mathrm{caps29}\;m\;h\;\mathrm{col} = \begin{cases} \mathrm{FrontMenu.total}\;(\mathrm{FrontMenu.value}\;29\;r\;m\;(h - m))\;(\mathrm{routedMenu}\;\mathrm{caps29}\;m\;14\;((\mathrm{stream}\;\mathrm{col}).\mathrm{map}\;(\mathrm{tag}\;\mathrm{code}))) & \text{if } m \le h,\\ 0 & \text{if } h < m. \end{cases}$$

Using the exact `eval%` + `decide +kernel` idiom already used in `8f0409550a:src/Uniform2752RetainedSelectionTab206..227.lean`:

1. **Materialize and kernel-verify the rate-independent `126`-cell (`21` cols × `6` lengths `m`) grouped menu table once** across `3` parallel column-group shards (`Cols 0..6`, `7..13`, `14..20`, `~117,400` records per shard, `< 1.5` GiB RSS per shard, **`0` bytes of literal table in `.lean` source**). Because `FrontMenu.Row = List (Nat × Nat × Int) × Nat` contains `Int` (`mandatory`) and core Lean 4 / `Mathlib.Tactic.Eval` has no default `ToExpr Int` instance, each shard opens the project's standard scoped `FastLit` (`ToExpr Int` + `ToExpr Nat`, `Uniform2752FinalPProductRankCertKFastStep.lean:81–95`):
   ```lean
   def computeMenuShard (c0 len : Nat) : List (List FrontMenu.Row) := ...
   open FastLit in
   noncomputable def menuShard0 : List (List FrontMenu.Row) := eval% computeMenuShard 0 7
   theorem menuShard0_eq : computeMenuShard 0 7 = menuShard0 := by decide +kernel
   ```
2. **Exact collapsed table size (`RetainedTablesFront2752.py`):** Across all `21 × 6 = 126` `(col, m)` cells, all `352,211` deletion records and `47,213` `BinKey`s collapse to **`7,949` `(Menu, weight)` rows** (`2,938` distinct `(m, Menu)` pairs referencing only **`856` distinct `(m, len, gap, c)` terms**).
3. **Per-rate `extra` check (`< 1` s per rate):** For each `r ∈ rates20`, pre-evaluate the `856` `terms 29 r m len gap c` vectors once in memory (or fold `FrontMenu.total` over the `7,949` materialized `menuShard0..2` rows = `158,980` multiply-adds across all `20` rates combined) to compute the `21 × 8` matrix `extraFast r h col = extraCol r h col`, and check `testSide L (fun h x => decide (x + extraSuffixAt (extraFast r) first z h ≤ B)) = true` by `decide +kernel`.

---

## 4. Part 3 & Part 4 — The `612`-case `front_le` dispatch and `Recorded.Tables` assembly

### 4.1 Discharging all `612` supported `(e, j, b)` cases (`front_all`)

1. **`21` `b = true` front slots (`288` `(e, j, true)` cases, `4 ≤ j < 36`):**
   For `b = true`, `upperRef 29 r first true Q29.K` is independent of `Q29.K` and equals the closed-form 3-element list `[0, if first = 0 then x else 0, x * (2 - first)]` with `x = ceildiv (r * (r - 1) * (r - 2) * 2^224) (2048^3)`. One boolean checker over the `9` endpoints and `j ∈ List.range 36` (`4 ≤ j`) verifies `(upperRef 29 (Recorded.firstRate e j true) (5 - j) true Q29.K).getD i.val 0 ≤ Raw.read (Recorded.rates e j true).fronts 225 i.val` for all `i : Fin 7` by `decide +kernel` in `< 0.2` s (`2,016` comparisons; note `(rateAt entries fronts j b).fronts = fronts.getD (frontSlot idx) 0` does not touch `entries1..33`).
2. **`38` `b = false` front slots (`324` `(e, j, false)` cases, `0 ≤ j < 36`):**
   * Combining `main_ok_r`, `extra_ok_r`, `split_ok`, and `split_sieve` gives for each of the `38` queried `(r_s, first_s, front_{k_s})` slots (`s < 38`) and `z < 7`:
     $$\mathrm{slot\_bound}\;s\;z : ((\mathrm{sieveRef}\;29\;r_s\;Q29.K).\mathrm{getD}\;\mathrm{first}_s\;[]).\mathrm{getD}\;z\;0 \le \mathrm{Raw.read}\;\mathrm{front}_{k_s}\;225\;z.$$
   * A finite dispatch table `slotOf (e j : Nat) : Nat` (`9 × 36 = 324` entries, `6` bits per entry = `1,944` bits = `488` hex chars) maps each `(e, j)` to `s < 38`, and one `decide +kernel` lemma (`< 0.2` s) verifies for all `e ∈ [1, 2, 3, 4, 5, 8, 13, 20, 33]` and `j ∈ List.range 36` that:
     `Recorded.firstRate e j false == r_(slotOf e j) && min (5 - j) 2 == first_(slotOf e j) && (Recorded.rates e j false).fronts == front_(k_(slotOf e j))`.
   * Rewriting by those three equalities reduces `Tariff.Board.frontCheck e j false` directly to `slot_bound (slotOf e j) i.val`.

### 4.2 ReadyList entry 49 (`RetainedFront612Ready2752.lean`) and `Recorded.Tables` assembly (`Uniform2752RetainedTablesAll.lean`)

`src/RetainedFront612Ready2752.lean` exports the ReadyList entry 49 theorem `Ready2752.RetainedFront612.checked` directly in terms of `frontNumerator r j b d := (upperRef 29 r (5 - j) b K29).getD d 0` and `(Retained.Recorded.price e j b).front d`, which is definitionally `Tariff.Board.frontCheck e j b` (`front_all`). `src/Uniform2752RetainedTablesAll.lean` then assembles `Recorded.Tables` and both unconditional `(1, 29)` bounds in `~30` lines:

```lean
theorem tables_all : Recorded.Tables where
  front := front_all
  middle := fun e j b he hj hb s hjs hs => Recorded.selection_all e he j hj b hb s hjs hs
  transport := fun e j b he hj hb => Tariff.Board.transportSpec_all e he j hj b hb

theorem first_retained_1_29 :
    W 1 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) +
        spillS (Event.width 1) 29) ≤ firstPrice 1 29 :=
  Recorded.first_bound_of_tables tables_all

theorem middle_retained_1_29 :
    W 1 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) ≤ midPrice 1 29 :=
  Recorded.middle_bound_of_tables tables_all
```

---

## 5. Exact file-level byte, memory, and timing budget for closing Route `S2`

| Proposed Module (on top of `2,445,163` B written `S2 + W23` overlay) | Role | Variant A (`519` splits, `38` fronts, **recommended**) | Variant B (`796` splits + `154` unqueried targets) | Peak Worker RSS & Kernel Replay Est. |
|---|---|---:|---:|---|
| `Uniform2752RetainedFrontSplits.lean` | `Alias29.Streams.decode` split payload (`17,453` B measured for `519` splits; `30,425` B measured for `796` splits + `154` targets) + `eval%` unpacker | **`18,800 – 19,400` B** (`17,453` B stream measured) | **`31,900 – 32,700` B** (`30,425` B streams measured) | `< 0.6` GiB, `< 3` s |
| `Uniform2752RetainedFrontMenuBridge.lean` + `MenuShard0..2.lean` (`4` files) | `routedMenu` equivalence proof (`~2.2` KB) + `3` `eval%` / `decide +kernel` shards (`7` cols each, `7,949` rows total, `0` B literal tables) | **`4,400 – 6,200` B** (est.) | **`4,400 – 6,200` B** (est.) | `< 1.8` GiB/shard, `10–30` s/shard (`3` parallel workers) |
| `Uniform2752RetainedFrontRates0..3.lean` (`4` files, `5` rates each) | Per-rate `safe_r` (`max 276 < 320` bits), `checkMainRate (finalWord r)`, `checkExtraRate` on `7,949` rows, and `split_sieve` assembly | **`6,600 – 11,500` B** (est.; `+6` KB if split into `20` 1-rate files) | **`7,500 – 13,000` B** (est.) | `< 2.5` GiB/worker, `35–95` s/worker (`4` parallel workers) |
| `RetainedFront612Ready2752.lean` + `Uniform2752RetainedTablesAll.lean` (`2` files) | `caps29_eq`, `288`-case `b = true` check, `324`-case `slotOf` dispatch (`488` hex chars), `Ready2752.RetainedFront612.checked`, `front_all`, `tables_all`, `first_retained_1_29`, `middle_retained_1_29` | **`3,600 – 5,400` B** (est.) | **`3,800 – 5,600` B** (est.) | `< 1.0` GiB, `< 5` s |
| **Total new Lean to close `Recorded.Tables.front` + `Tables`** | **Closes `(1, 29)` end-to-end with `0` open premises** | **`33,400 – 42,500` B** (`33.4 – 42.5` KB; `44.7 – 53.8` KB if raw hex) | **`47,600 – 57,500` B** (`47.6 – 57.5` KB; `69.9 – 79.8` KB if raw hex) | **`< 2.5` GiB peak RSS**, `~160–420` CPU s across `9` small files |
| **Full closed Route `S2` exclusive `(1, 29)` total (over `core_50`)** | `2,445,163` B measured written `S2 + W23` + new `Tables.front` & `Tables` modules (`+ 0–25` KB reserve if `RetainedConcrete`/`RankPacking` need sharding) | **`2,478,163 – 2,512,063` B** (**`2.48 – 2.51` MB raw**; **`-26.93` to `-26.96` MB net** vs `29.44` MB baseline) | **`2,492,363 – 2,527,063` B** (**`2.49 – 2.53` MB raw**; **`-26.91` to `-26.95` MB net**) | Ready for integrated VM build + `lean4export` + `comparator` gate |

---

## 6. Deferred post-`S2` 51-cell options (`S1a` and `S1b`)

Per plan of record, **do not pursue `S1a` or `S1b` until Route `S2` above is closed and verified in the VM**. For completeness, both remain available once `S2` lands (`HeavyRetainedCompression2752.md` §4):

* **Option `S1a` (Deferred):** Adopt unsplit `B1-A` (`UniformHeavy2752.heavy_from_original`, `2,673` B at `91d409e0a3`, `595.570903 ≤ 713.58` $\mu\text{G}$, `118.01` $\mu\text{G}$ spare), parameterize the `35` `L1b` modules (`97.9` KB) over `q ∈ {29..45}` to reuse `S2`'s `2.28` MB `L1` `FirstCover` engine across all `51` 8-endpoint cells for `3.2` (`j < 26`), and keep `W20` `FirstSource.middle` for `3.3` (`26 ≤ j < 36`; `-50` to `-76` KB marginal delta at `(1, 29)`).
* **Option `S1b` (Deferred):** Under unsplit `B1-A`, run the load-grouped 8-endpoint `FirstCover` tables through `j < 36` (`536–552` triples/cell, `+0.55` to `+0.95` MB est. across `51` cells) so `FirstCover.first_row` + `FirstCover.middle_row` close **both `3.2` and `3.3` for all `51` cells**, disconnecting `HeavyFirstMiddle2752` (`720` exclusive modules = `-1,928,814` B measured) and bypassing unwritten `3.3.2` `RequiredBooks` (`-1.13` to `-1.73` MB net vs `S1a`).
