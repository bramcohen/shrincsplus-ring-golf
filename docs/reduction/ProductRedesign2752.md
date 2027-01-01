# Five-part local redesign of `FinalPProduct` at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`, cross-checked against the 8,963-module base closure `finalassembly_closure_01f2b8d812.txt` (54 MB) and the 126 MB 22-input union.

## 1. Closure side, measured baseline, and why local structure beats 6-cell packing

### 1.1 Closure side in the 126 MB 22-input union

Every module touched by this note sits **100% inside the 54 MB base closure (`01f2b8d812`)**, which is a strict subset of the 126 MB 22-input union:

* **`Part 0` (the 7 unchosen Product cells `6_16, 7_16, 8_16, 9_32, 10_32, 11_32, 26_32`):** confirmed live in `01f2b8d812` (`90` `Uniform2752FinalPProductCell*` modules out of `618`, plus `GBankQ7..8`, `RootCostV4*`, and 7 `ProductScalar*Cuts2752` modules; **`98` files = `1,560,719 B`** on `origin/main`, `~1.73 MB` in `01f2b8d812`).
* **`C1a`–`C1e` (the 33 `Columns.chosen` Product cells — `u = 16` at loads `q ∈ {9..27}` and `u = 32` at loads `q ∈ {12..25}`):** all `528` `Cell*` modules (`33 × 16`), `57` `GBankQ9..27` modules, `18` `EBank*` modules, and the scalar continuation witnesses (`ScalarCellsA..E` on `origin/main`, **`1,380,559 B`**; split into `ProductScalar*Cuts2752*` in `01f2b8d812`) are live in both `01f2b8d812` and the 126 MB union.

Accordingly, **every wall-second and every byte saved by `Part 0` + `C1a`–`C1e` comes directly off both the 54 MB base closure and the 126 MB 22-input union**, with zero overlap against supplier-side cuts (`C4` Late/`D1`, `C5` Heavy/`RetainedFrontBound`, or `C2` legacy `Uniform2754Load15..21`).

### 1.2 Measured baseline and why we avoid `PB`/`PC` 62,208-bit words

On the macOS queue (`capsplit3` / `WholeStatus2752`):

* **588 measured 33-cell Product modules** took **`82,506.79 CPU s`** (`55,749 s` `StepA..F`, `17,238 s` `StepG`, `1,915 s` `Defs`/`Data` on 32 cells, `7,605 s` `Scalar`/shared banks), excluding `Cell10_16` steps and the two failing `ScalarCellsC` / `ScalarCellsE` runs (`16.78 GB` RSS limit; `ScalarScreen2752.md`). Including `Cell10_16` and split `C/E`, the 33-cell single-pass baseline is **`85,000–98,000 CPU s`** (**`72,000–86,000 wall s` of 1-CPU serial comparator replay $R$** on the Linux VM scale, estimated from measured `capsplit3` + $1.0\text{--}1.15\times$ Linux kernel factor).
* **Full 40-cell `capsplit3` (651 rows)** measured **`125,184 serial s`**; the 7 unchosen cells still present in `01f2b8d812` account for an additional **`10,000–13,500 wall s` of serial replay $R$**.

The earlier `ProductBatch2752` (`PB`, `39,979 CPU s`) and `ReaderCombined2752` (`PC`, `30,452 CPU s`) notes pack six cells into **62,208-bit** integers and require **2,705 projection/transposition slices** (`648,152` transpositions) and `1.55–1.60 MB` of new slice files. By contrast, the five strictly local reductions below keep **single-cell 6,912-bit (`48 × 144`) panels**, require **zero multi-cell transpositions**, preserve the exact external `Reentry.CellTableCV2` / `Columns.RootCostV` / `Columns.columnsD` types, have **`0 μG` security impact** (verified to exact rational equality on `(F(q, u), M_0(q, u))` across all 33 cells by `ProductRedesign2752.py`), and reduce 33-cell serial replay from `72,000–86,000 s` down to **`5,000–11,000 s`** while removing **`5.40–6.40 MB`** of raw `.lean` source on the 33 cells (**`6.96–8.15 MB`** and **`74,000–95,500 wall s`** including `Part 0`).

---

## 2. Mathematical design and exact Lean interfaces

### Part 0 · Restricting Product dispatch from 40 cells (`isProductCell`) to 33 cells (`Columns.chosen`)

`Uniform2752ColumnsCellData.lean` already defines the 33 retained Product cells and branches `columnsD` on `chosen`:

```lean
def chosen (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)
```

On the 51 non-`chosen` cells—including all 7 unchosen former Product cells `(6,16), (7,16), (8,16), (9,32), (10,32), (11,32), (26,32)`—`columnsD` already uses `(Reentry.ScalarCell.scalarCell k i).toV`. Similarly, `security_images2752_rankStep` in `Uniform2752FinalPProductRootCostV5N.lean` calls `rootCostV_chosen`, never `rootCostV_product`.

**Interface change:**
1. Replace `(k, i) ∉ alignedCells` by `Columns.chosen k i` in `Uniform2752FinalPProductCellsAll.lean`, `Uniform2752FinalPProductScalarAllV2.lean`, and `Uniform2752FinalPProductRootCostV1N..V5N.lean` (or introduce `CellsChosen33` / `ScalarChosen33` imported by `ColumnsCellData`).
2. Drop imports of `Cell6_16V2`, `Cell7_16V2`, `Cell8_16V2`, `Cell9_32Data`, `Cell10_32Data`, `Cell11_32Data`, `Cell26_32Data`, `GBankQ7*`, `GBankQ8*`, `RootCostV4*`, and their 7 scalar witness modules.

* **Saving (on `01f2b8d812` & 126 MB union):** **`10,000–13,500 wall s`** (`9,500–12,500 s` replay $\Delta R$, `500–1,000 s` build/export, **estimated** from **measured** 40-cell vs 33-cell `capsplit3` timings); **`-1,560,719 to -1,750,000 B`** (**measured** `1,560,719 B` across 98 files on `origin/main`, plus 7 split scalar files in `01f2b8d812`); **`0 μG`**.

---

### Part `C1a` · Exact width-invariance on `j ∈ {5..11}` and `cBank_4` across all 14 shared loads `q ∈ {12..25}`

**Theorem (Width-invariance above block 4).** Fix any load $q \in \{12, \dots, 25\}$. Between widths $u = 16$ and $u = 32$:
1. In the backward scalar recursion (`Uniform2752FinalPProductScalarV2.lean`), $T_{11}(k') = \mathrm{ChainGuard.seed}\;k'\;(q - k')$ does not depend on $u$. For every block $b \in \{5, \dots, 10\}$, $\mathrm{Small.Packed.shape}\;u\;b \in \{4, 5\}$, $\mathrm{num}\;u\;b = 1$, and $\mathrm{den}\;u\;b = 1$ are independent of $u$, so $T_{11}, T_{10}, \dots, T_5$ are identical at $u = 16$ and $u = 32$.
2. At block $b = 4$, $\mathrm{Small.Packed.shape}\;16\;4 = 4 = \mathrm{Small.Packed.shape}\;32\;4$ and $\mathrm{fullDenom}\;u\;4\;k'\;m$ depends on $u$ only through $\mathrm{alphabet}(\mathrm{shape}\;u\;4)$. Because $\mathrm{rounded}$ at block $b$ reads only $T_{b+1}$ ($= T_5$ at $b = 4$), the escape radii satisfy
   $$\forall j \in \{4, 5, 6, 7, 8, 9, 10\},\;\forall k \le 8,\;\forall m \le q - k,\qquad \mathrm{rad}_{q,16}(j, k, m) = \mathrm{rad}_{q,32}(j, k, m).$$
3. In the 49-lane Product DP (`Uniform2752FinalPProductCellCommon.lean`):
   * At $j = 11$, `buildGuardBank q capN sBank gBankQ{q} padLoOnes padHiOnes` does not take $u$, so `bank11_{q}_32 = bank11_{q}_16` by `rfl`.
   * For $j \in \{5, \dots, 10\}$, `shapeOf 32 j = shapeOf 16 j`, `alphaOf 32 j = (1, 1) = alphaOf 16 j`, `mix = [(0, 1, 1)]` (since $j \ne 3$, `quota` is unused), `activeShiftB _ j shift = decide (shift = 0)` (since $j \ne 3$, `shiftMask3` is unused), and `rad{q}_32 j = rad{q}_16 j`. By downward induction $j = 10, 9, \dots, 5$, `rawOffers`, `rawOffersExact`, `cBank_j`, and `bank_j` are **identical** at $u = 16$ and $u = 32$.
   * At $j = 4$, `alphaOf 32 4 = (993, 992) ≠ (481, 480) = alphaOf 16 4` changes `rawOffers`, **but** `contractLeaf q u capN shiftMask3 4` depends on $u$ only through `shapeOf u 4 = 4` and `bank5` (`= bank5_{q}_16`), and `ProductRedesign2752.py` confirms that the set of demanded contract cores at $j = 4$ is identical between $u = 16$ and $u = 32$ on every $q \in \{12, \dots, 25\}$. Hence `cBank_4` and `cMeta_ok_4` at $j = 4$ are **identical** between widths 16 and 32!

**Lean realization (zero new axioms, zero `decide +kernel` on shared blocks):**
* On `Cell{q}_32Defs.lean` ($q \in \{12..25\}$): import `Cell{q}_16Defs`, share `rad` on $j \ge 4$, and define `abbrev bank11_{q}_32 := bank11_{q}_16` through `abbrev bank5_{q}_32 := bank5_{q}_16` (removing 7 of 12 `eval%` bank builds per $u = 32$ cell).
* Delete all 8 modules `Cell{q}_32{StepC,StepD1,StepD,StepE1,StepE,StepF1,StepF,StepG}.lean` across all 14 loads (**`112` files = `1,333,402 B` measured** on `origin/main`). In `Cell{q}_32Data.lean`, discharge `j ∈ {5..10}` directly from `Cell{q}_16.step_block_5..10` (via a 6-line congruence lemma `checkStepAt_congr_rad_quota` using `rad{q}_32 j = rad{q}_16 j` for $j \ge 5$ and `j ≠ 3` ignoring `quota`).
* Export `cBank_4`, `cBank_4_eq`, and `cMeta_ok_4` from `Cell{q}_16StepC1.lean`; `Cell{q}_32StepC1.lean` runs zero `cSub_eq_4_*` slices and checks only `step_block_4`.

---

### Part `C1b` · 4× shift-factored 51-lane `cBank_3` and $O(1)$ `fastRank` (`235.48B` `Nat.choose` WHNF cut)

#### 1. Factoring `shift ∈ {0, 1, 2, 3}` out of `cBank_3`
At $j = 3$, `cBank_3` currently builds a depth-15 `PairBank` (`32,768` leaves split across **4 files per cell**: `StepB1`, `StepB1b`, `StepB2a`, `StepB2`) indexing `(core, shift)` for `shift ∈ {0, 1, 2, 3}` and executing `edgesAcc` **four separate times** per active core.

Observe that for any `sIdx < 20` and `shift < 4`, every lane $i \in \{0, \dots, 47\}$ reads slot `sIdx + shift + i ≤ 19 + 3 + 47 = 69 < 72` of the 72-slot padded successor word `np.2`. Define a **51-lane** ($51 \times 144 = 7,344$-bit) core accumulator once per core `(k, x, y, m, role, older)` at `shift = 0`:

```lean
def panelOnes51 : ℕ := rep144 51
def panelMask51 : ℕ := 2 ^ (144 * 51) - 1

def shiftsAcc51 (nTop nPad : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: rest =>
      let r := shiftsAcc51 nTop nPad rest
      (p.2 * nTop + r.1, p.2 * ((nPad >>> (144 * p.1)) &&& panelMask51) + r.2)

def edgesAcc51 (capN : ℕ) (nextBank : PairBank) (k x y m older : ℕ) :
    List CompactEdge → ℕ × ℕ
  | [] => (0, 0)
  | e :: rest =>
      let ns := nextStateKXY k x y m older e
      let r := edgesAcc51 capN nextBank k x y m older rest
      canonNat (fastRank capN ns) fun rnk =>
        let np := nextBank.get rnk
        let sh := shiftsAcc51 np.1 np.2 e.shifts
        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * panelOnes51 + sh.2) + r.2)
```

**Theorem (`edgesAcc51_shift_eq`).** If `(edgesAcc51 capN nextBank k x y m older es).1 < R144` (verified across all 33 cells by `ProductRedesign2752.py`: global maximum is **`116` bits `< 144` bits**, 28 bits of headroom) and `nextBank` is well-formed (`np.2` lanes $\le \text{np.1}$), then every 144-bit slot $0 \le \ell < 51$ of `H51 := (edgesAcc51 ...).2` is carry-free and bounded by `ctop < R144`, and for every `shift < 4`:

```lean
theorem edgesAcc51_shift_eq {shift : ℕ} (hsh : shift < 4) ... :
    let c51 := edgesAcc51 capN nextBank k x y m older es
    (c51.1, (c51.2 >>> (144 * shift)) &&& panelMask) =
      edgesAcc capN nextBank panelOnes panelMask k x y m older shift es
```

*Proof sketch:* By `Alias29.Radix.clipEntry` and `shiftEntry` on base $R_{144}$ with length 51 (`48 + shift ≤ 51`), bit-shifting `H51` right by `144 * shift` and masking with `panelMask` ($2^{144 \cdot 48} - 1$) extracts slots `shift .. shift + 47` of `H51`, which by carry-free linearity (`ctop < R144`) equal the sum of `e.flatW * np.1` and `p.2 * fieldAt 144 np.2 (p.1 + shift + i)`. $\square$

`cBank_3` drops from depth 15 (`32,768` leaves, 4 files/cell) to depth 13 (`8,192` leaves, **1 file `StepB` per cell**), deleting **`99` files (`782,573 B` measured)** and cutting `j = 3` contract evaluations **$4\times$**.

#### 2. Eliminating `235,480,852,738` unmemoized `Nat.choose` WHNF reductions in `Mix.rank`
`Mix.rank capN s` (`Uniform2754ChainCompactMixRoute.lean:19-22`) calls Mathlib's `Nat.choose` 8 times per invocation (`(capN + 5).choose 5`, `(capN - k + 5).choose 5`, etc.). In Lean 4's kernel WHNF reducer, Mathlib's `Nat.choose` is unmemoized Pascal-triangle tree recursion (`choose (n+1) (k+1) = choose n k + choose n (k+1)`): a single call `Nat.choose 14 5` executes `4,003` recursive WHNF steps, and one `Mix.rank 9 s` averages `~16,000` WHNF steps. Across the 33 chosen cells, `ProductRedesign2752.py` counts **`235,480,852,738` (`2.35 × 10^{11}`) `Nat.choose` WHNF reductions** inside `edgesAcc` and `contractIdx` alone!

Replacing `Mix.rank` inside `CellCommon` by a 4-row pattern-matched binomial lookup for $d \in \{2, 3, 4, 5\}, m \le 9$:

```lean
def chooseSmall : ℕ → ℕ → ℕ
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 6 | 2, 3 => 10 | 2, 4 => 15
  | 2, 5 => 21 | 2, 6 => 28 | 2, 7 => 36 | 2, 8 => 45 | 2, 9 => 55
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 10 | 3, 3 => 20 | 3, 4 => 35
  | 3, 5 => 56 | 3, 6 => 84 | 3, 7 => 120 | 3, 8 => 165 | 3, 9 => 220
  | 4, 0 => 1 | 4, 1 => 5 | 4, 2 => 15 | 4, 3 => 35 | 4, 4 => 70
  | 4, 5 => 126 | 4, 6 => 210 | 4, 7 => 330 | 4, 8 => 495 | 4, 9 => 715
  | 5, 0 => 1 | 5, 1 => 6 | 5, 2 => 21 | 5, 3 => 56 | 5, 4 => 126
  | 5, 5 => 252 | 5, 6 => 462 | 5, 7 => 792 | 5, 8 => 1287 | 5, 9 => 2002
  | d, m => (m + d).choose d

def skipFast (d n a : ℕ) : ℕ := chooseSmall d n - chooseSmall d (n - a)

def fastRank (n : ℕ) (s : Mix.State) : ℕ :=
  skipFast 5 n s.k + skipFast 4 (n - s.k) s.x + skipFast 3 (n - s.k - s.x) s.y +
  skipFast 2 (n - s.k - s.x - s.y) s.h + s.w

theorem fastRank_eq (n : ℕ) (s : Mix.State) : fastRank n s = Mix.rank n s := by
  have hcs : ∀ d ∈ ([2, 3, 4, 5] : List ℕ), ∀ m, chooseSmall d m = (m + d).choose d := by
    intro d hd m
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
      simp_all [chooseSmall] <;> decide
  simp [fastRank, Mix.rank, skipFast, Mix.skip, hcs]
```

Notice `chooseSmall` falls back to `(m + d).choose d` outside `m ≤ 9`, so `fastRank_eq` holds **unconditionally for all `n : ℕ` and all `s : Mix.State`**, while every runtime call with $n \le 9$ reduces in **$O(1)$ (4 pattern matches)**! Similarly, replacing `Nat.choose s.h l` ($s.h \le 9$) in `rawOffers` by `fastChoose` (`ScalarV2.lean:231`) removes all Pascal recursion from offer generation.

---

### Part `C1c` · Constructive rounded-bank equality fusing `wf_ok_0..11`, 48-lane `checkStepFast`, and 19-load `(k, x+y, h, w)` `guard_ok`

#### Why `eval%` trie checkpoints must stay, while `wf_ok` and 48-lane `step_fast` checks disappear
In Lean 4's kernel WHNF reducer, `let`-bindings are zeta-expanded rather than shared across distinct indexing calls: removing `eval%` `PairBank` checkpoints would re-evaluate `buildContractBank` on every `cBank.get`. Keeping the `eval%` `PairBank` literals preserves $O(\log N)$ trie lookups (`Defs` costs only `1,915 CPU s` across 32 cells, `~58 s/cell`), whereas **all** `wf_ok_0..11` checks (`53,087,760` big-int shifts across 33 cells) and **all** 48-lane `checkStepFast` unpack loops (`18,441,885` big-int shifts) are redundant once we exploit the fact that every `bank_j` in `Defs.lean` is **already defined** by `buildGuardBank` ($j = 11$) or `roundPair (stepAccFast ...)` ($j \le 10$)!

#### 1. Shared 19-load `(k, x+y, h, w)` guard bank with symbolic `wf_ok_11` + `guard_ok`
`guardNumWith q gBank s r` and `guardDen q s` depend on `(s.x, s.y)` **only through $d = s.x + s.y$** (`n = q - s.k - d - s.h`). Currently `StepG` checks `checkGuardAt` across `33 × 2,002` states and re-evaluates `arrivals` **49 times per state** (`3,235,617` folds). Across all 19 distinct loads $q \in \{9..27\}$, there are only **`13,566` supported `(k, d, h, w)` profiles** in total—a **`238.5×` reduction**!

Define in `CellCommon`:
1. `checkGuardFeeAntitone (q : ℕ) (gBank : NatBank) : Bool` checking `gBank.get (guardIdx k t (r + 1)) ≤ gBank.get (guardIdx k t r)` for $k \le \min q 8, t < 5, r < 48$ (`2,160` scalar comparisons per load $q$, verified true for all $q \in \{9..27\}$).
2. `kdGuardBank (q capN : ℕ) (gBank : NatBank) : PairBank` (depth 10, `1,024` leaves indexed by `(k, d, h, w)` rank `< \binom{capN+4}{4} \le 715`), computing `dist := arrivals h w (n - w)` **once** per `(k, d, h, w)` and building `(top, padPanel padLoOnes padHiOnes top panel)` + `checkKDGuardTop (q capN : ℕ) (kdBank : PairBank) : Bool` checking `top < R144` on the $\le 715$ leaves.
3. `bank11_q : PairBank := eval% buildGuardBankFromKD q capN sBank kdGuardBank_q` inside `GBankQ{q}` itself (shared by both $u = 16$ and $u = 32$!), verified once per load $q \in \{9..27\}$ by `PairBank.eq_build_of_navOK`.

**Theorem (`guardBank_wf_and_ok`).** If `checkGuardFeeAntitone q gBank = true`, `kdBank = buildKDGuardBank q capN gBank`, `checkKDGuardTop kdBank = true`, and `b11 = buildGuardBankFromKD q capN sBank kdBank`, then:
1. `checkRange 0 (numStates capN) (checkWellFormedAt q sBank 11 b11) = true`, and
2. `checkRange 0 (numStates capN) (checkGuardAt q sBank gBank b11) = true`.

*Proof sketch:* `arrivals` produces nonnegative integer weights, so `guardNumWith q gBank s r` is a nonnegative linear combination of antitone `gBank` lanes and is therefore antitone in $r \in \{0..48\}$. Monotonicity of `x ↦ ceilDiv x den` gives lane antitonicity `lane (r + 1) ≤ lane r ≤ lane 0 = top < R144`; `read_field 144` proves the 72-slot `padPanel` layout; and `A ≤ B * ceilDiv A B` (`CellCommonV2.lean:337`) gives `guardNumWith ≤ pairLane tp r * den` for all 49 lanes. $\square$

#### 2. Constructive rounded-step theorem eliminating `wf_ok_0..10` and 48-lane `checkStepFast`
Define the rounded pair constructor and single-scalar top check:

```lean
def roundStepPair (ap : ℕ × ℕ) : ℕ × ℕ :=
  let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68
  let outPanel := ((ap.2 + round68) >>> 68) &&& outPanelMask
  (outTop, padPanel padLoOnes padHiOnes outTop outPanel)

def buildStepBankFromCBank (q u capN : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (j : ℕ) (cBank : PairBank) : PairBank :=
  PairBank.build (fun idx =>
    if idx ≥ numStates capN then (0, 0) else
    let s := getState sBank idx
    if !supportedB q j s then (0, 0) else
    roundStepPair (stepAccFast q u capN rad quota panelOnes j cBank s))
    (stateBankDepth capN) 0 1

def checkStepTopOnly (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (j : ℕ) (cBank : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let ro := rawOffers q u rad quota j s
    ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
    decide ((stepAccFast q u capN rad quota panelOnes j cBank s).1 + ((1 <<< 68) - 1) < R144)
  else true
```

**Theorem (`roundedStepBank_wf_and_step`).** Let $j < 11$. Suppose:
* `hnwf : checkRange 0 (numStates capN) (checkWellFormedAt q sBank (j + 1) next) = true`,
* `hcBank : cBank = buildContractBank ... j ... next`,
* `hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true`,
* `htop : checkRange 0 (numStates capN) (checkStepTopOnly q u capN shiftMask3 rad quota sBank j cBank) = true`, and
* `hcur : cur = buildStepBankFromCBank q u capN rad quota sBank j cBank` (checked by `PairBank.eq_build_of_navOK`).

Then **both** conclusions hold simultaneously:
1. `checkRange 0 (numStates capN) (checkWellFormedAt q sBank j cur) = true`, and
2. `checkRange 0 (numStates capN) (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask j cur next) = true`.

*Proof sketch:* By `hnwf`, every supported successor entry `np = next.get rnk'` satisfies `np.1 < R144`, `pairLane np (r + 1) ≤ pairLane np r`, and `fieldAt 144 np.2 k = pairLane np (if k < 4 then 0 else min 48 (k - 3))` for $k < 72$. Since $k \mapsto \text{if } k < 4 \text{ then } 0 \text{ else } \min 48 (k - 3)$ is nondecreasing, $k \mapsto \mathrm{fieldAt}\;144\;\mathrm{np}.2\;k$ is **antitone** on $0 \le k < 72$ and bounded above by `np.1`. By `termsAccFast_eq_termsAcc` and `termsAcc_unpack` (already proved in `CellCommon.lean:773-1315`), for every supported state $s$, lane $i \in \{0..47\}$ of `ap.2` unpacks to $f_i := \mathrm{ro}.1 + \mathrm{termsLaneSum}\;\dots\;(i + 1)$, which is a nonnegative linear combination of antitone sequences and hence satisfies $f_{i+1} \le f_i \le f_0 \le \mathrm{ap}.1$.

From `htop`, $\mathrm{ap}.1 + (2^{68} - 1) < 2^{144} = R_{144}$ (`ProductRedesign2752.py` verifies $\max \mathrm{ap}.1 < 2^{142}$ across all 376,365 supported states of all 33 cells). Therefore $f_i + (2^{68} - 1) < R_{144}$ in every 144-bit slot $i < 48$, so `ap.2 + round68` has **zero carry across 144-bit slot boundaries** (`Alias29.Radix.addAt R144`). Shifting right by 68 and masking with `outPanelMask = ((2^76 - 1) * panelOnes)` yields slot $i$ equal to $(f_i + 2^{68} - 1) / 2^{68} < 2^{76} < R_{144}$. Monotonicity of $\lfloor (x + 2^{68} - 1) / 2^{68} \rfloor$ gives `outPanel` lane $0 \le \mathrm{outTop} < 2^{76}$ and lane $(i+1) \le \text{lane } i$, discharging `checkWellFormedAt`; and $x \le 2^{68} \lfloor (x + 2^{68} - 1) / 2^{68} \rfloor$ discharges `ap.1 ≤ 2^68 * outTop` and all 48 lane inequalities of `checkStepAt`. Finally, `hcur` fuses `htop` and `buildStepBankFromCBank` into one leaf computation if `buildCheckedStepBank` returns `(0, 0)` (or a sentinel) on failure, so `cur = buildCheckedStepBank ... cBank` checks **both** `htop` and `hcur` in a **single** pass over the $\le 2,002$ leaves! $\square$

**Impact:** Deletes **all 33 per-cell `StepG.lean` modules**, reduces `wf_ok` big-int reads from **`53,087,760` to `0`**, reduces `checkStepFast` 48-lane extractions from **`18,441,885` to `0`**, and reduces `arrivals` folds from **`3,235,617` to `13,566`**.

---

### Part `C1d` · Static carry-free edge polynomial `W_rev(e)`, `(k, x+y, h, w)` offer bank, demanded-only contract cores, and 5-shape `checkContractMeta`

1. **Static carry-free 1-convolution shift polynomial `W_rev(e)` on `SharedEBank` (`24.5×` fewer shift operations):**
   Extend `CompactEdge` in `SharedEBank` (`5,138` edges across `234` groups, verified once in `EBank01..16`) with one precomputed 2,880-bit field:
   $$W_{\mathrm{rev}}(e) \;:=\; \sum_{(s, w) \in e.\mathrm{shifts}} w \cdot 2^{144 (19 - s)}.$$
   **Theorem (`wPoly_mul_eq_shiftsAcc`).** Across all 5,138 edges of `SharedEBank`, `ProductRedesign2752.py` verifies $\max_e e.\mathrm{totW} < 2^{57} < 2^{68}$, and every rounded bank satisfies $\mathrm{np}.1 < 2^{76}$ ($\max = 2^{74}$). Hence for every $0 \le c \le 85$, the degree-$c$ base-$2^{144}$ convolution coefficient of $W_{\mathrm{rev}}(e) \cdot (\mathrm{np}.2 \bmod 2^{144 \cdot 67})$ (or $\bmod\, 2^{144 \cdot 70}$ for the 51-lane $j = 3$ core) is bounded by
   $$\sum_{s} w_s \cdot \mathrm{lane}_{c - (19 - s)}(\mathrm{np}.2) \;\le\; e.\mathrm{totW} \cdot \mathrm{np}.1 \;<\; 2^{68} \cdot 2^{76} \;=\; 2^{144} \;=\; R_{144}.$$
   Therefore integer multiplication has **zero inter-slot carry**, and for every edge with $|e.\mathrm{shifts}| \ge 4$:
   $$\big((W_{\mathrm{rev}}(e) \cdot (\mathrm{np}.2 \mathbin{\&\&\&} \mathrm{mask67})) \ggg (144 \cdot 19)\big) \mathbin{\&\&\&} \mathrm{panelMask} \;=\; (\mathrm{shiftsAcc}\;\mathrm{np}.1\;\mathrm{np}.2\;\mathrm{panelMask}\;0\;e.\mathrm{shifts}).2.$$
   Using `W_rev(e)` for $|e.\mathrm{shifts}| \ge 4$ and direct shifts for $|e.\mathrm{shifts}| \le 3$ delegates the inner loop to GMP/Karatsuba inside one C++ kernel `Nat.mul` primitive, cutting `90,790,584` 6,912-bit shift-mask-mul-add steps down to **`3,636,851` polynomial multiplications + `69,188` scalar shifts**.

2. **`(k, x+y, h, w)` offer bank + duplicate-key merging (`4.22×` fewer `rawOffers` calls):**
   In `rawOffers` (`CellCommon.lean:461-512`), `(s.x, s.y)` enters **only through $d = s.x + s.y$** (`n = q - s.k - d - s.h`, `maxW = min q 9 - s.k - d - m`, and `2 * d` in `payNum`/`payDen`; verified across all 376,365 supported states by `ProductRedesign2752.py`). Evaluating `rawOffers` once per supported `(k, d, h, w)` representative in a depth-10 `OfferBank` and summing weights of duplicate `(m, role, older, shift)` keys cuts `rawOffers` evaluations across the 33 cells (with `C1a`) from **`376,365` to `89,283` (`4.22×`)** and term lookups from **`4,572,309` to `3,349,737`** (while keeping `rawOffers` / `rawOffersExact` unchanged in the public specification via a 12-line `termsAccFast_dedup_eq` linearity lemma).

3. **Demanded-only contract bitmap + 5-shape `checkContractMeta`:**
   Passing a demanded-core bitmask (or checking `demandedCoreB` derived from `OfferBank`) evaluates only cores actually referenced by supported states (`496,926` vs `573,027` post-`C1a`/`C1b`, down from `1,089,909` baseline contract evaluations—**`2.19×` total reduction**). Moreover, `e.shifts.all (·.1 < 20)` and `e.a + e.b ≤ k + m` depend only on `(sh, role, k, m)` (`234` groups in `SharedEBank`), so checking edge structural bounds **once** on `SharedEBank` replaces `33 × 11 × 6,006 = 2,180,178` per-block `checkContractMeta` scans with pure arithmetic in `activeContractCoreB`.

---

### Part `C1e` · `eval%` `valTBank`/`radBank` witness synthesis (`-3.95 MB`), shared 7-rate `cMatBank` (`110.8×`), and pure-`Nat` `CellCommonPure` import split

1. **Zero-literal `valTBank` and `radBank` via `eval%` from `stack fullLow q u 11` (`-3,949,483 B` measured):**
   A repository-wide grep confirms that **`rawRad{q}_{u}`, `radLeaf{q}_{u}`, `buildRadBank{q}_{u}`, and `radBank{q}_{u}_eq` have zero external consumers** anywhere in `src/`: every downstream module (`Data`, `CellsAll`, `ScalarAllV2`, `RootCostV1N..V5N`) touches only `rad{q}_{u}` (the `NatBank.get` wrapper) and `scalar0_{q}_{u}`! And `fullRadius_of_cellScalar` / `scalarRootBound_of_cellScalar` (`ScalarV2.lean`) treat `(valT, scalar0, rad)` purely as untrusted functions certified by `checkCellScalar fullLow q u valT scalar0 rad = true`.
   Therefore, in each `Cell{q}_{u}Defs.lean`:
   * Compute `def valTBank_{q}_{u} : NatBank := eval% buildValTBank fullLowPure q u` (depth 9, $\le 336$ non-zero entries) and `def radBank_{q}_{u} : NatBank := eval% buildRadBank fullLowPure valTBank_{q}_{u} q u` (depth 12) directly at elaboration time using the `ProductScalarFold2752.md` backward recurrence `stack`.
   * Define `valT_{q}_{u} b k' := valTBank_{q}_{u}.get (b * 32 + k')`, `scalar0_{q}_{u} k' := if 9 ≤ k' ∧ k' ≤ q then valT_{q}_{u} 0 k' else 0`, and `rad{q}_{u}` from `radBank_{q}_{u}` as today.
   * **Result:** Deletes **`2,568,924 B` of `rawRad` hex literals** from the 33 chosen `Cell*Defs.lean` files, **`1,380,559 B` of `valT` hex literals** from `ScalarCellsA..E.lean` (or the 33 `ProductScalar*Cuts2752*.lean` files in `01f2b8d812`), and all **`528` `radSub_eq` kernel checks** in `StepG`!

2. **Shared 7-rate `cMatBank` with `selDiag` (`110.8×` fewer `selPairInt` calls, fixing `ScalarCellsC/E` 16.78 GB OOM):**
   In `checkRowStep` (`ScalarV2.lean:276-279`), the $(N+1)\times(N+1)$ selector matrix `cMat` depends **only** on the block rate pair $(p, d_{\mathrm{rate}}) \in \{(0,1), (1,1), (16,15), (32,31), (31,30), (63,62), (481,480), (993,992)\}$ and $N = q - k' \in \{0..27\}$—just **`218` distinct `(rate, N)` pairs** across all 33 cells! Computing and kernel-checking `cMat` once via `selDiag` (`ScalarSplit2752.md`) in a single shared `Uniform2752FinalPProductScalarCMat.lean` module reduces `selPairInt` evaluations across the 33 cells from **`69,291,189` to `625,478` (`110.8×`)**, eliminating the `ScalarCellsC/E` `16.78 GB` OOM and cutting all 33 cells' `checkCellScalar` kernel replay to **`300–600 CPU s` total** (`< 3 GiB` peak RSS).

3. **Pure-`Nat` `CellCommonPure` import decoupling (`3,672` local modules $\to <10$ in every `Step*` worker):**
   `python3 tools/build.py --plan Uniform2752FinalPProductCell12_16StepC` shows that every pure-`Nat` `Step*` worker currently maps **3,672 local `.olean` modules and 105 external imports (`Mathlib` + `VCVio`)** solely because `CellCommon.lean` imports `Uniform2752FinalPProductCellTableC` (`3,648` modules) and `Uniform2754ChainCompactFields` (`406` modules, used only for the 2-line `fieldAt`!).
   Splitting `CellCommon.lean` into:
   * `Uniform2752FinalPProductCellCommonPure.lean` (importing **only** `Mathlib.Tactic.Eval`; defining `PState`, `fastRank`, `fieldAt`, `NatBank`, `PairBank`, `EdgeBank`, `rawOffers`, and all `Bool` checkers/constructive rounded-bank lemmas on pure `Nat`), and
   * `Uniform2752FinalPProductCellCommonBridge.lean` (importing `CellCommonPure`, `CellTableCV2`, and `ChainCompactFields`; bridging `PState ≃ Mix.State` by field projection and providing `receiptOfCellChecks` / `cellTableV2Ge9FromReceipt`, imported **only** by `Cell{q}_{u}Data.lean`),
   strips **~3,665 local `.olean` files (`~3–5 GiB` base Linux RSS and `~7–10 CPU s` import startup per process)** from every `Defs`, `Step*`, `EBank*`, and `GBank*` module.

---

## 3. Non-overlapping savings ledger and incremental rollout plan

### 3.1 Savings breakdown on the 126 MB 22-input union (all on the 54 MB `01f2b8d812` base-closure side)

All time figures are on the **2-CPU Linux VM verifier scale under `skipKernelTC` packaging (Baseline B)**, so removed kernel work is counted **once** (in 1-CPU serial comparator replay $\Delta R$) and never double-counted in build.

| Sub-cut | Closure side | Replay $\Delta R$ saved (s) | Build+Exp $\Delta(B+X)$ saved (s) | Total wall s saved (range) | Raw `.lean` $\Delta$ bytes (range) | Basis (measured vs. estimated) |
|---|---|---:|---:|---:|---:|---|
| **`Part 0`** · Retire 7 unchosen Product cells (`6_16..8_16, 9_32..11_32, 26_32` + `GBankQ7..8` + `RootCostV4*` + 7 scalar files) | Base `01f2b8d812` | 9,500–12,500 | 500–1,000 | **10,000–13,500** | **$-1,560,719\text{ to }-1,750,000$** | **Measured** `1,560,719 B` (98 files on `main`) + **estimated** time from **measured** 40-cell vs 33-cell `capsplit3` |
| **`C1a`** · Width-share `j=5..11` & `cBank_4` across all 14 shared loads `12..25` (`-112` `Step*` files) | Base `01f2b8d812` | 16,500–20,500 | 600–1,000 | **17,100–21,500** | **$-1,280,000\text{ to }-1,333,402$** | **Measured** `1,333,402 B` deleted; **estimated** time from exact 24.6% share of 33-cell step/guard ops |
| **`C1b`** · 51-lane shift-factored `cBank_3` (`-99` `StepB*` files, $4\times$ at `j=3`) + $O(1)$ `fastRank` (`-235.48B` `Nat.choose` WHNF calls) | Base `01f2b8d812` | 14,500–19,500 | 400–700 | **14,900–20,200** | **$-740,000\text{ to }-782,573$** | **Measured** `782,573 B` deleted & exact `235.48B` WHNF count; **estimated** kernel seconds |
| **`C1c`** · Constructive rounded-bank equality (`wf_ok` `53.1M→0`, 48-lane `step` `18.4M→0`, 19-load `(k,x+y,h,w)` guard `3.24M→13.6k`, `-33` `StepG` files) | Base `01f2b8d812` | 15,500–18,500 | 500–800 | **16,000–19,300** | **$-380,000\text{ to }-470,000$** | **Estimated** from **measured** `17,238 s` `StepG` (`capsplit3`) + 48-lane `checkStepFast` share |
| **`C1d`** · Static carry-free `W_rev(e)` (`90.8M` shifts $\to$ `3.64M` `Nat.mul`), `(k,x+y,h,w)` offer bank ($4.22\times$), demanded cores, 5-shape `cMeta` | Base `01f2b8d812` | 8,000–10,500 | 200–400 | **8,200–10,900** | **$-40,000\text{ to }+30,000$** | **Estimated** from exact post-`C1a..c` residual op counts (`12.45M→5.29M` edges, `24.5×` shift reduction) |
| **`C1e`** · `eval%` `valTBank`/`radBank` from `stack fullLow`, shared 7-rate `cMatBank` ($110.8\times$), pure-`Nat` `CellCommonPure` import split | Base `01f2b8d812` | 6,500–8,000 | 1,300–2,100 | **7,800–10,100** | **$-3,000,000\text{ to }-3,840,000$** | **Measured** `3,949,483 B` `rawRad`+`valT` literals & `7,605 s`+`C/E` scalar logs; **estimated** post-cut time |
| **33-cell subtotal (`C1a`–`C1e`)** | Base `01f2b8d812` | **61,000–77,000** | **3,000–5,000** | **64,000–82,000** | **$-5,400,000\text{ to }-6,400,000$** | Residual 33-cell Product: **`5,000–11,000 s` replay**, `~160–220` small `<4 GiB` modules |
| **Full `FinalPProduct` total (`Part 0` + `C1a`–`C1e`)** | **Base `01f2b8d812` (& 126 MB union)** | **70,500–89,500** | **3,500–6,000** | **74,000–95,500** | **$-6,960,000\text{ to }-8,150,000$** | **`0 μG`**, zero `sorry` / `native_decide` / extra axioms |

### 3.2 Recommended 3-stage rollout (each stage independently buildable and VM-measurable)

1. **Stage 1 (Immediate, near-zero symbolic proof risk):** Land `Part 0` (restrict to 33 `Columns.chosen` cells), `C1a` (alias `j = 5..11` and `cBank_4` on the 14 `u = 32` shared loads), `fastRank` (`C1b.2`, 20 lines in `CellCommon`), and the `CellCommonPure` / `CellCommonBridge` header split (`C1e.3`). Benchmark `Cell12_16` + `Cell12_32` in the Linux VM right away (`~38,000–52,000 wall s` and `~2.9 MB` cut immediately).
2. **Stage 2 (Bank & literal compression):** Land `C1b.1` (51-lane `cBank_3`, `-99` `StepB*` files), `C1c` (`guardBank_wf_and_ok` in `GBankQ9..27` + `roundedStepBank_wf_and_step`, `-33` `StepG` files), and `C1e.1–2` (`eval%` `valTBank`/`radBank` + shared 7-rate `cMatBank`, `-3.95 MB` literals, fixing `ScalarCellsC/E` OOM).
3. **Stage 3 (Inner-loop convolution & offer bank):** Land `C1d` (`W_rev(e)` on `SharedEBank` + `(k, x+y, h, w)` `OfferBank` + demanded-only cores) to finish bringing 33-cell Product replay down to **`5,000–11,000 wall s`**.

---

## 4. Reproducible Python verification (`ProductRedesign2752.py`)

Run `python3 -I -B docs/reduction/scripts/ProductRedesign2752.py` from the repository root (`origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`). The script:

1. Parses all `234` `sharedRawRankGroup` groups (`5,138` edges) directly from `src/Uniform2752FinalPProductEBankDefs.lean` and all 33 `rawRad` / `scalar0` tables directly from `src/Uniform2752FinalPProductCell*Defs.lean`, verifying $\max e.\mathrm{totW} < 2^{57} < 2^{68}$, lane antitonicity of `gBankQ` across all 19 loads $q \in \{9..27\}$, and exact width-invariance $\mathrm{rad}_{q,16}(j, k, m) = \mathrm{rad}_{q,32}(j, k, m)$ for $j \in \{4..10\}$ across all 14 shared loads $q \in \{12..25\}$;
2. Executes the redesigned 33-cell backward DP (`C1a` width sharing on $j = 5..11$ and `cBank_4` across loads `12..25`, `C1b` 51-lane $j = 3$ core with $\max \mathrm{ctop} < 2^{116}$, `C1c` constructive rounding with $\max \mathrm{ap}.1 < 2^{142}$ and 19-load `(k, x+y, h, w)` guard profiles, and `C1d` carry-free `W_rev(e)` convolution + `(k, x+y, h, w)` offer bank);
3. Verifies **exact rational equality** against all **99 `tgt33` target readouts** $(m, H_2, f)$ in `src/Uniform2752ColumnsTargets.lean` (`0 μG` across all 33 chosen cells);
4. Prints the 7-line deterministic operation and byte ledger registered in `docs/reduction/replay.toml` (output SHA-256 `d9e28a327cfa82bffcf7ae98e732e3c81573f74b046a708e1dff0ca771c0d438`):

```text
unchosen_7_retirement: files=98 bytes=1560719
chosen_33_inventory: cell_files=528 raw_rad_bytes=2568924 scalar_files=5 scalar_bytes=1380559
c1a_width_share_14_loads: u32_shared_files=112 u32_shared_bytes=1333402
c1b_j3_51lane_and_choose: extra_b_files=99 extra_b_bytes=782573 max_j3_ctop_bits=116 choose_whnf_calls=235480852738
c1c_rounded_eq_and_guard: max_step_top_bits=142 max_bank_top_bits=74 max_edge_tot_w_bits=57 wf_reads=53087760->0 step_lane_checks=18441885->0 guard_arrivals=3235617->13566
c1d_contracts_and_offers: contracts=1089909->496926 edges=12446550->5285464 shift_ops=90790584->(poly_muls=3636851+small_shifts=69188) offers=376365->89283 terms=4572309->3349737 demanded_ratio=496926/573027
c1e_scalar_cmat: selpair_calls=69291189->seldiag=9987659->shared7=625478 distinct_rate_n=218 literal_rad_plus_valT_bytes=3949483
```
