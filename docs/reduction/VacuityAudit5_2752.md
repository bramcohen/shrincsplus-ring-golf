# Vacuity audit: J3 75-pair band port and pointwise large-load heavy bill at 2,752

Audit against `main` at `b5d5963075c0b428438f045685c89c7220e1e5a8`. Each
audited declaration is checked for:

1. **Joint satisfiability of hypotheses** (no `False`-producing premise, no
   mutually inconsistent binders, no empty quantification or summation domain),
   with an explicit concrete instance;
2. **Non-triviality and failure safety** (strictly positive on concrete
   witnesses, and no silent coercion of a failed evaluation or missing row into
   a `0` upper bound);
3. **Downstream fit and open physical inputs** (whether the proved conclusion
   and its unfolded definitions match the exact type and mathematical quantity
   required by downstream consumers on the 2,752 security route, and which
   premises remain physical inputs still to be proved).

## Summary verdict

| # | Declarations | Files and commit | Verdict |
|---|---|---|---|
| 1 | `InteriorFold.Bands.Port.jointPairs`, `affinePairs`, `rowKernel`, `rowEval`, `pairBound`, `pairTotal`, `covered` | `src/Uniform2752InteriorBandPort.lean`, `src/Uniform2752InteriorBandPairs.lean`, `src/Uniform2752InteriorBandPairRows_q4.lean`–`q28.lean` (`bramcohen/bandport-j1`, `b7d61b2f0e2c4a8421eef3c3f05438c451df26a5`) | **PASS** |
| 2 | `LargePort.heavy_of_pointwise` (`Pointwise.sweep`, `first`, `middle`, `finalDate`) | `src/Uniform2752LargeDirect.lean` and supporting `src/Uniform2752Large*` modules (`bramcohen/w2-large-projections`, `a7148501e752e067a7dd5bb3cebaac6f28ccb565`) | **PASS** *(with one H3 table-routing note on 4 of 408 triples)* |

---

## 1. J3 75-pair interior band port (`bramcohen/bandport-j1`, `b7d61b2f0e2c4a8421eef3c3f05438c451df26a5`)

The J3 port implements §§1–3 and the `rowKernel` specialization of §4 of
[BandPort2752](BandPort2752.md) in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Port` across
`src/Uniform2752InteriorBandPort.lean`, `src/Uniform2752InteriorBandPairs.lean`,
and the 25 per-load modules `src/Uniform2752InteriorBandPairRows_q4.lean`
through `src/Uniform2752InteriorBandPairRows_q28.lean`.

```lean
def rowKernel (rs : Table) : Kernel := fun k q c p =>
  if p = previous k q c then xOf (rs k q) c else 0

theorem jointPairs (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (paid : DrawPaid p f)
    {cs : Fin 3 → ℕ → ℕ} {N : ℚ} (wt : PairBound f cs)
    (tot : PairTotal cs N) : 2^20 * bill ≤ N

theorem affinePairs (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤
      1446026997566/10^9 + 123/1000)
    (late : lateSum ≤ 1144)
    (p : ∀ k q, PathsAt (I k q) k q) (cover : Covers p)
    {f : Kernel} (paid : DrawPaid p f)
    {cs : Fin 3 → ℕ → ℕ} (wt : PairBound f cs)
    (tot : PairTotal cs 2224520771) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375
```

In `src/Uniform2752InteriorBandPairs.lean`, taking `affineKernel : Kernel := rowKernel affineAt`
discharges the two numerical hypotheses unconditionally:

* `pairBound : PairBound affineKernel pairCs` (dispatching `pair_0_4` through
  `pair_2_28` via `onePair`, `weight_k_q`, `ysum_k_q`, and `arith_k_q`);
* `pairTotal : PairTotal pairCs 2224520771` (from `pairTotalNat`, summing the 75
  `pairCs` ceilings `2,220,768,243` and the 75 `spillTicks` ceilings `3,752,528`).

### Specific soundness checks

1. **Failed per-case evaluation can never silently become `0`.**
   * `Inputs.roundedValue` (`src/Uniform2752InteriorBandProgram.lean:24`,
     unfolding to `Uniform2752InteriorBandValue.value` at
     `src/Uniform2752InteriorBandValue.lean:119`) returns `Option Nat`, yielding
     `none` if `¬ st.2.isEmpty` (leftover changes after block `0`). Neither
     `Uniform2752InteriorBandPort.lean` nor any imported module unwraps
     `roundedValue` with `Option.getD _ 0`.
   * Both `BandProof.eval` (`src/Uniform2752InteriorBandProgramSound.lean:28`,
     `inputs.roundedValue = some (f k q c (previous k q c))`) and `RecurTarget`
     (`src/Uniform2752InteriorBandTargets.lean:94`,
     `∃ x, value … = some x ∧ ratValue … ≤ x`) require equality to `some …`. If
     per-case evaluation fails (`roundedValue = none`), `BandProof.eval` reduces
     to `none = some …`, which is uninhabited (`False`), blocking construction
     of `DrawPaid` rather than producing a `0` bound. Likewise `rowEval`
     (`src/Uniform2752InteriorBandPort.lean:122`) requires an explicit
     hypothesis `ev : inputs.roundedValue = some n`.
   * Inside `value`, if flag `0` were absent from `st.1` (or `outputVec` were
     shorter than `initial`), `(lookup st.1 0).getD []` would evaluate the dot
     product to `0`, but `Program.Checked.entry`
     (`src/Uniform2752InteriorBandProgram.lean:60–62`) simultaneously bounds
     `∑_{p.count s = c} p.init s * e 0 s ≤ (inputs.initial.getD c 0 : ℚ) * (qat inputs.outputVec c).2`,
     forcing the physical trace budget `p.amount` (and via `BandProof.pay` the
     summed path mass) to `≤ 0`; a positive-mass band cannot escape through a
     missing flag vector.
   * For table lookups in `affineKernel = rowKernel affineAt`, `xOf rs c`
     (`src/Uniform2752InteriorFoldTickDefs.lean:24`) returns `0` on `find? = none`,
     which could otherwise reject a valid case or hide a missing key. First,
     `covered` (`src/Uniform2752InteriorBandPairs.lean:269`, dispatching
     `covered_0_4` through `covered_2_28` by `decide +kernel`) proves in Lean
     that for every `k : Fin 3`, `4 ≤ q ≤ 28`, and `c ∈ cases selected k q`,
     `((affineAt k q).find? fun r => r.key == c).isSome = true`. Independent
     inspection of all 25 `Uniform2752InteriorBandPairRows_q*.lean` files
     confirms **9,704 rows across the 75 pairs, zero duplicate keys, exact
     key-list equality with `bands_k_q` (`cases selected k q`)**, and
     `0 ≤ Y ≤ X` on every row (with the exact 9 structural-zero rows at
     `q = 4`, `branch = false`, `e = 4`, `j ∈ {1, …, 4 - k.val}`, matching
     `bands_k_q`). Second, even if `xOf` returned `0` on a positive-mass case,
     `DrawPaid` bounds the physical band average **above** by `xOf / D`, so an
     erroneous `0` would make `DrawPaid` *unsatisfiable*, never unsound.

2. **`rowKernel` keying and off-predecessor behavior.**
   * `Kernel` (`src/Uniform2752InteriorBandAssembly.lean:14`) is
     `Fin 3 → ℕ → Case → ℕ → ℕ`, taking `(k, q, c, p)` where
     `c = (branch, e, j) : Bool × ℕ × ℕ` and `p : ℕ` is the predecessor cap.
   * `rowKernel rs` (`src/Uniform2752InteriorBandPort.lean:119–120`) tests
     `if p = previous k q c then xOf (rs k q) c else 0`, where
     `previous k q c = prev q (selected k q c.1 c.2.2) c.2.1`
     (`src/Uniform2752InteriorBandAssembly.lean:17`) is the largest cap `< e` in
     the selected plan for `(k, q, branch, j)` (or `0` at the first band).
   * Thus `rowKernel` is keyed by `(k, q, c)` at the exact selected predecessor
     `p = previous k q c`, returns `0` whenever `p ≠ previous k q c`, and
     matches `BandProof.eval`, `kernelCost`, and `pairY` (`pairY_row` rewrites
     `if_pos rfl` on every `c ∈ cases selected k q`).

### Joint satisfiability and concrete instances

* **Closed unconditional Lean witness for `jointPairs` (no unproved physical assumptions).**
  Note that in `BandProof`, `Program.charge` (`src/Uniform2752InteriorBandTraces.lean:22`)
  multiplies by `if marked p.mark 0 u.1 u.2 then 1 else 0`, where
  `marked` (`src/Uniform2752InteriorFoldRecur.lean:62`) is `∃ i : Fin r, …` with
  `r = inputs.blocks.length`; hence any positive-charge `BandProof` requires at
  least one block (`r ≥ 1`).
  * Set `I := fun _ _ => Unit`. For every `k : Fin 3`, `q : ℕ`, define
    `p k q : PathsAt Unit k q` with `paths := {()}`,
    `key := fun _ => ⟨false, 1, 0⟩`, and `mass := fun _ _ _ => 1`. Because
    `1 ∈ dates k false = Ico 1 28` and `0 ≤ q`, `valid` and `pos` hold for all
    `k, q`, and `Covers p` holds (`∑_{x ∈ {()}} 1 = 1 ≥ 1`).
  * Let `D_nat (k : Fin 3) (q : ℕ) : ℕ := (16 * 2^k.val)^q * 2^200`, and take
    the constant kernel `f := fun k q _ _ => D_nat k q`.
  * For any `k`, `4 ≤ q ≤ 28`, and `c ∈ cases selected k q`, instantiate
    `X := Unit`, `J := Unit`, `M := D_nat k q`, one non-first block
    `B₀ : BlockIn := ⟨false, [⟨0, [[⟨0, 0, 0, 0, 1, 0, 0⟩]], [], []⟩]⟩`
    (`x = 1`, advancing `(M, 0)` to `(M, M)`), and
    `inputs := ⟨1, 1, [(M, 0)], [], [B₀], [1]⟩`. Then
    `inputs.roundedValue = some M = some (f k q c (previous k q c))`,
    `inputs.exactValue = (M : ℚ) ≤ M` (`RecurTarget` holds), and
    `inputs.outputVec = [((M : ℚ), (M : ℚ))]`. Take
    `prog : Program Unit := ⟨fun _ _ _ => 1, fun _ _ _ => True, fun _ => (M : ℚ), fun _ => 1, fun _ => 0⟩`,
    `v := fun _ _ => (M : ℚ)`,
    `e := fun L _ => if L = 0 then (M : ℚ) else 0`, and
    `trace := fun _ => ((), fun _ => ())`. Using row allowance `⟨1, 0, 0⟩` on
    `marked = true` and `⟨0, 0, 0⟩` on `marked = false` at `L = 0`, all seven
    fields of `Program.Checked` hold; `marked` holds at `⟨0, by decide⟩ : Fin 1`,
    giving `prog.charge ((), fun _ => ()) = (M : ℚ)`. Since `p.members selected c`
    has cardinality `1` on the unique first band of `(false, 1)` and `0` on all
    other bands, `∑_{i ∈ members} avg (avg 1) * (M : ℚ) ≤ (M : ℚ)` holds on
    every band (`DrawPaid p f`).
  * Setting `cs k q := ⌈W k q * ((cases selected k q).card : ℚ)⌉₊` and
    `N := ∑ k : Fin 3, ∑ i : Fin 28, if 4 ≤ i.val + 1 then (spillTicks k (i.val+1) + cs k (i.val+1) : ℚ) else 0`
    satisfies `PairBound f cs` and `PairTotal cs N`, yielding a non-trivial
    bound `0 < 2^20 * bill ≤ N` (`bill > 0`).

* **Intended affine instance (`f := affineKernel`, `cs := pairCs`, `N := 2224520771`).**
  * `wt := pairBound` and `tot := pairTotal` are already proved in Lean. Every
    `pairCs k q` on the 75 active pairs was checked in Python to equal the exact
    ceiling `⌈W k q * pairY affineKernel k q / ((16 * 2^k.val)^q * 2^200)⌉` and
    to match the 75-entry table of
    [SplitAudit2752](Uniform2754WorkerThreeSplitAudit2752.md#pair-ceilings-for-the-replay)
    entry for entry.
  * On the 9 structural-zero rows (`q = 4`, `branch = false`, `e = 4`,
    `j ∈ {1, …, 4 - k.val}`), `u · 2^t = 2^(4 + k.val + t) ≤ 128 < 512` for all
    `t < 4 - k.val`, so no physical non-triple interior failure can have first
    date `j ≤ 4 - k.val`; hence every member of `p_phys` in those 9 bands has
    `mass = 0`, which is compatible with `xOf (affineAt k 4) c = 0` (`M = 0` in
    the 1-block `BandProof` above). Across all 9,704 bands, the scalar replay of
    [SplitAudit2752 §5](Uniform2754WorkerThreeSplitAudit2752.md#5-reproduction)
    verifies `D · m_c ≤ f_c ≤ Y_c = xOf (affineAt k q) c`.
  * For `affinePairs`, combining `S := ⟨5713/4002, 0, 0, 0, 0⟩` (`hS := rfl`),
    `retain` at `F = 1136 ≤ 1446.026997566` (deliverable **W**), `late` at
    `L = 1144` (deliverable **L**), and `(p_phys, cover, paid, pairBound, pairTotal)`
    satisfies all hypotheses jointly.

### Downstream fit and remaining unproved physical inputs

* **Downstream fit.**
  * `bill` in `jointPairs` unfolds definitionally (`rfl`) to
    `Ordinary2754.Triple.Repair.Lag.Physical.totalCost Ordinary2754.Triple.Repair.Lag.Physical.exactRows`.
    Specializing `jointPairs` at `pairBound` and `pairTotal` yields
    `2^20 * totalCost exactRows ≤ 2224520771`, which is the exact target
    statement of deliverable **J3** in [LeanRemaining2752](LeanRemaining2752.md).
  * Dividing by `2^20` gives `totalCost exactRows ≤ 2224520771 / 2^20`
    (`≈ 2121.468329 µG ≤ 4271 / 2 = 2135.5 µG`), matching the `joint` premise of
    `hM1_of_fold` (`src/Uniform2752LocalFourHM1Fold.lean:45`),
    `hM1_of_balance` (`src/Uniform2752LocalFourHM1Fold.lean:33`), and
    `SecurityInputsNarrow.security_inputs_fold`
    (`src/Uniform2752SecurityInputsFold.lean:64`).
  * `affinePairs` (and `fromTicks`) directly proves
    `10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375`, which is
    definitionally equal (`rfl`) to the `hM1` premise of
    `External.Strong2754P.Narrow.security_images2752_rankStep`
    (`src/Uniform2752FinalPProductRootCostV5N.lean:114`).
* **Premises that remain unproved physical inputs:**
  1. **J1 (`p` and `cover : Covers p`):** constructing the finite path schedule
     `p : ∀ k q, PathsAt (I k q) k q` (including `pos` and `valid`) and proving
     the pointwise cover `1 ≤ ∑ x ∈ (p k q).paths, (p k q).mass x a r` on
     `interiorD k q a r ∧ Helpers.A k q a r` for `4 ≤ q ≤ 28`
     ([BandCover2752](BandCover2752.md)).
  2. **J2 (`paid : DrawPaid p affineKernel`):** for each of the 75 pairs and
     every `c ∈ cases selected k q` (9,704 cases total), constructing a
     `BandProof X J (p k q) c (fun x => avg (fun a => avg ((p k q).mass x a))) affineKernel`,
     which packages `prog.Checked` (physical transition and entry-sieve bounds
     via `physical_program`), `RecurTarget` (monotone rounding of `ratValue` to
     `value`), `eval : inputs.roundedValue = some (affineKernel k q c (previous k q c))`
     (checked evaluation at `previous k q c` matching `xOf (affineAt k q) c`),
     and `pay` (whole-fibre trace sum of unconditional double averages times
     `(16 * 2^k.val)^q * 2^200` bounded by `prog.charge u`).
  3. **Outside J3 (for `fromTicks` / `affinePairs`):** the retained bound
     `retain` (**W**, `(∑ i : Fin 26, retainedAt i) ≤ F + 123/1000`) and the
     late bound `late` (**L**, `lateSum ≤ 1144`).

---

## 2. Pointwise large-load heavy bill (`bramcohen/w2-large-projections`, `a7148501e752e067a7dd5bb3cebaac6f28ccb565`)

`LargePort.heavy_of_pointwise` lives in `src/Uniform2752LargeDirect.lean:69` in
namespace `Short2755.Primary.RootGame.Alias29.Reentry.LargePort`, building on
`Uniform2752LargePort.lean`, `Uniform2752LargePortTotals.lean`,
`Uniform2752LargePortExit.lean`, `Uniform2752LargePortSpill.lean`,
`Uniform2752LargeOriginalCaps.lean`, and `Uniform2752LargeDateCaps.lean`.

```lean
structure Pointwise : Prop where
  sweep : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * rp k (i+1) ≤ sweepTicks k (i+1)
  first : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * mass (range 26) k (i+1) ≤ firstPrice k (i+1)
  middle : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * mass (Ico 26 36) k (i+1) ≤
      midPrice k (i+1) + W k (i+1) * middleSpill k (i+1)
  finalDate : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤
      dateCap k (i+1) j

theorem heavy_of_pointwise (h : Pointwise) : 10^6 * largeBill coreHeavy ≤ 71358/100
```

### Structure and absence of hidden sign traps

* In `LargePort.heavy` (`src/Uniform2752LargePort.lean:160`), `hH1_of_inputs`
  (`src/Uniform2752HeavyBillParts.lean:75`) is specialized to
  `Rp := rp` (`hR := le_rfl`), `A := keepAll` (`True`), and four empty bad-ticket
  sets `B₁ = B₂ = B₃ = B₄ = ∅` (`cover` vacuous since `¬ True` is `False`).
* `Uniform2752LargeDirect.lean` instantiates `Prices` with the concrete witness
  `direct : Prices` (`lines 43–52`), setting
  `direct.middle k q := mass (Ico 26 36) k q - middleSpill k q` and
  `direct.lastTicks k q j b := if b = 0 then dateCap k q j else 0`. Note that
  `direct.middle k q` can be negative when `mass (Ico 26 36) k q < middleSpill k q`,
  which is sound because neither `Physical` nor `Arithmetic` assumes
  `0 ≤ p.middle k q`: `Physical.mid` reduces to `le_refl` by `sub_add_cancel`,
  and `Arithmetic.mid` rewrites `W * (mass - middleSpill) ≤ midPrice` via
  `mul_sub` and `sub_le_iff_le_add` to `Pointwise.middle`.
* All numerical summations are discharged in Lean by `decide +kernel` + `linarith`:
  * `sweepTotals` (`src/Uniform2752LargePortTotals.lean:42`): `1,199,707`,
    `4,037,459`, `47,150`;
  * `firstPrice_sum` (`src/Uniform2752LargeDirect.lean:20`):
    `390,492,639 - 1,518,252 = 388,974,387 ≤ 390,189,042`;
  * `midPrice_sum` + `spillTotal` (`src/Uniform2752LargeDirect.lean:24`,
    `src/Uniform2752LargePortSpill.lean:24`):
    `(9,286,386 - 29,459) + 21,242 = 9,256,927 + 21,242 = 9,278,169 ≤ 9,286,386`;
  * `perDate` + `dateTotal` (`src/Uniform2752LargeDateCaps.lean:56`,
    `src/Uniform2752LargePortTotals.lean:65`): `114,961,936`.

### Satisfiability of the four ground probability comparisons

Because every symbol inside `Pointwise` is a fixed, closed Lean definition,
`Pointwise` has no free witness parameters: it is a closed conjunction of
**`78 + 51 + 51 + 408 = 588` ground rational inequalities** on the 2,752
probability space. Satisfiability of `Pointwise` is therefore equivalent to the
truth of all 588 ground inequalities for the actual probabilities and tabulated
caps.

Unfolding `live k i` (`src/Uniform2752LargeCut.lean:162`,
`28 < i + 1 ∧ i + 1 < edgeCut k`) and `edgeCut k`
(`src/Alias29ContactsWaveCases.lean:33`, `(69, 73, 74)` for `k = 0, 1, 2`),
every `live k i` has `i < 73 < 98`, so `i ∈ range 98` neither truncates any live
pair nor hits an out-of-range zero fallback in any of the four cap tables.
Checking all 588 entries against the paper upper bounds and Python replays gives:

1. **`Pointwise.sweep` (78 inequalities: `k = 0, q = 46…68`; `k = 1, q = 46…72`; `k = 2, q = 46…73`) — SATISFIABLE (TRUE).**
   * The three lists in `sweepTicks` have lengths `23, 27, 28`, matching
     `46 ≤ q < edgeCut k` one-to-one with strictly positive integers throughout
     (minimum `1` at `k = 2, q = 71…73`).
   * On each of the 78 pairs, `rp k q = Pr[Event.regular k a r]` is bounded
     above by the forward/backward regularity sum `R⁺(16·2^k, q)` of
     [DeepSweep](DeepSweep.md) (`scripts/deep_sweep_forward.py`), and every
     tabulated integer equals `⌈W k q · R⁺(16·2^k, q)⌉` (verified across all 78
     pairs with minimum ceiling slack `0.02039696` ticks).

2. **`Pointwise.first` (51 inequalities: `k ∈ {0, 1, 2}`, `q = 29…45`) — SATISFIABLE (TRUE).**
   * The three lists in `firstOriginal` have length `17`, covering `29 ≤ q ≤ 45`
     one-to-one with strictly positive integers (minimum `4,893` at `k = 2, q = 45`;
     at `(k = 1, q = 29)`, `firstPrice 1 29 = 48,351,916 - 1,518,252 = 46,833,664`).
   * Although `mass (range 26) k q = ∑_{j=0}^{25} prob q (deepAt j k q)` omits
     `Helpers.A`, the events `deepAt j` are pairwise disjoint (`deepSum_ind`), so
     `mass (range 26) k q = Pr[⋃_{j<26} deepAt j] ≤ Pr[¬ T] + ∑_{j<26} Pr[deepAt j ∧ T]`
     for the internal permanent count test `T` (`Helpers.A`) of
     [DeepFull §1](Uniform2754WorkerThreeDeepFull.md).
   * For all 50 pairs `(k, q) ≠ (1, 29)`, `firstPrice k q = firstOriginal k q`
     is `⌈W(u, q) · (S(u, q) + r(u, q))⌉`, which already includes both the full
     exceptional spill `Pr[¬ T] ≤ S(u, q)` and the retained schedule bound `r(u, q)`.
   * At `(k = 1, q = 29)` (`u = 32, q = 29`), splitting exit bracket `(3, 5]`
     (`≥ 4,852,425.043877` ticks) into `(3, 4]` (`≤ 2,676,529.055882`) and
     `(4, 5]` (`≤ 657,643.661256`) reduces that single pair's pre-ceiling bound
     by at least `1,518,252.326739 ≥ 1,518,252` ticks
     ([DeepFull §2](Uniform2754WorkerThreeDeepFull.md#2-split-one-of-the-exit-ranges)),
     giving `W 1 29 · mass (range 26) 1 29 ≤ ⌈z + y⌉ ≤ ⌈z + x⌉ - 1,518,252 = firstPrice 1 29`.

3. **`Pointwise.middle` (51 inequalities: `k ∈ {0, 1, 2}`, `q = 29…45`) — SATISFIABLE (TRUE).**
   * By pairwise disjointness of `deepAt j` (`26 ≤ j < 36`),
     `mass (Ico 26 36) k q = Pr[⋃_{26≤j<36} deepAt j] ≤ ∑_{26≤j<36} Pr[deepAt j ∧ T] + Pr[¬ T ∧ ∃ j ∈ [26, 36), deepAt j]`.
   * On `T`: for the 50 pairs `(k, q) ≠ (1, 29)`,
     `W(u, q) · ∑_{26≤j<36} Pr[deepAt j ∧ T]` is bounded by the schedule sum of
     [Large §§2–3](Uniform2754WorkerThreeLarge.md), whose exact ceilings are
     `middleOriginal k q = midPrice k q` (verified across all 50 pairs, minimum
     ceiling slack `0.03289431` ticks). At `(1, 29)`, the same `(3, 5] → (3, 4] + (4, 5]`
     exit split saves at least
     `106,434.115835 - 62,654.442015 - 14,320.388608 = 29,459.285212 ≥ 29,459`
     ticks on that pair, so the `T` part is bounded by
     `1,397,158 - 29,459 = 1,367,699 = midPrice 1 29`.
   * Off `T`: [DeepFull §3](Uniform2754WorkerThreeDeepFull.md#3-the-middle-part-of-the-exceptional-draws)
     proves **pointwise at each `(k, q)`** that intersecting the 10-boundary
     13-center event with `∃ j ∈ [26, 36), deepAt j` gains a factor `q / 512`
     from an intermediate resolving center (`t = 24` or `t = 5, 4, 3`), so
     `Pr[¬ T ∧ ∃ j ∈ [26, 36), deepAt j] ≤ middleSpill k q`. Because
     `Pointwise.middle` keeps `W k q * middleSpill k q` as an exact rational
     before summing (`∑ W · middleSpill = 21,241.181899… ≤ 21,242` in
     `spillTotal`), no per-row ceiling inflation is introduced.

4. **`Pointwise.finalDate` (408 inequalities: `k ∈ {0, 1, 2}`, `q = 29…45`, `j = 36…43`) — SATISFIABLE (TRUE), with H3 table-routing caveat.**
   * `dates` in `src/Uniform2752LargeDateCaps.lean` contains `8 × 3 = 24` lists
     of `17` strictly positive integers (minimum `4` at `k = 2, j = 42, q = 41…45`),
     generated from `scripts/deep_final.py` (digest `f7eae39c…`, total
     `114,961,936 = 114,961,731 + 205` ticks).
   * Each `dateCap k q j` is the sum of the nine per-label integer ceilings of
     [DeepFinal §4](DeepFinal.md#4-incorporating-the-joint-weights), which is a
     valid paper upper bound on the unrestricted `W k q * prob q (deepAt j k q)`
     at every triple `(k, q, j)`.
   * **Important H3 routing note (`DeepFinal` vs `HighTerminal2752`):**
     Deliverable **H3** in [LeanRemaining2752](LeanRemaining2752.md) instructs
     using [HighTerminal2752 §5](Uniform2754WorkerThreeHighTerminal2752.md)
     (`108,970,753` ticks total, one degree-3 weighted ceiling per triple).
     Comparing all 408 triples of `dateCap` (`DeepFinal`) against the 408 row
     ceilings of `HighTerminal2752` shows that while `HighTerminal2752` is
     `5,991,183` ticks lower in sum, its coarse `λ(σ) = ⌈64 e₃(X₀)/e₃(Yₐ)⌉` and
     `64 E K*` pruning allowance exceed `DeepFinal`'s `dateCap` on **4 of the
     408 triples** (all at `j = 37`):
     * `(u = 32, q = 39, j = 37)`: `dateCap = 2589 < 2593 = HighTerminal` (`-4`),
     * `(u = 16, q = 40, j = 37)`: `dateCap = 770 < 773 = HighTerminal` (`-3`),
     * `(u = 32, q = 40, j = 37)`: `dateCap = 1051 < 1062 = HighTerminal` (`-11`),
     * `(u = 32, q = 41, j = 37)`: `dateCap = 417 < 420 = HighTerminal` (`-3`).

     Consequently, if the Lean proof of **H3** follows `HighTerminal2752` rather
     than `DeepFinal`, it cannot close those 4 triples by transitivity into the
     current `dateCap`; instead, `LargeDateCaps` (or `direct.lastTicks` / `dateTicks`
     in `LargePort.heavy`) should use `HighTerminal2752`'s 408 ceilings directly
     (whose total `108,970,753` has `5,991,183` ticks of slack below `114,961,936`).

*(Minor hygiene note: `src/Uniform2752LargeDirect.lean` omits a `#print axioms heavy_of_pointwise` line at the end of the file.)*

### Downstream fit and remaining unproved physical inputs

* **Downstream fit.**
  * The conclusion of `heavy_of_pointwise`,
    `10^6 * largeBill coreHeavy ≤ 71358/100`, is definitionally equal (`rfl`) to
    the `hH1` premise of
    `External.Strong2754P.Narrow.security_images2752_rankStep`
    (`src/Uniform2752FinalPProductRootCostV5N.lean:115`), with no remaining
    `Rp`, `A`, `B₁…B₄`, or arithmetic sum premises.
* **Premises that remain unproved physical inputs (the four fields of `Pointwise`):**
  1. **`Pointwise.sweep` (H1, 78 pairs):** formalizing the [DeepSweep](DeepSweep.md)
     regularity majorant and per-pair integer comparison
     `W k q * rp k q ≤ sweepTicks k q` for `46 ≤ q < edgeCut k`.
  2. **`Pointwise.first` (H2 early part, 51 pairs):** formalizing the
     [First](Uniform2754WorkerThreeEarlyFirst.md) + [DeepFull §2](Uniform2754WorkerThreeDeepFull.md)
     unrestricted early bound `W k q * mass (range 26) k q ≤ firstPrice k q` for
     `29 ≤ q ≤ 45` (including the `(3, 4]` + `(4, 5]` exit split at `(32, 29)`).
  3. **`Pointwise.middle` (H2 middle part, 51 pairs):** formalizing the
     [Large §§2–3](Uniform2754WorkerThreeLarge.md) schedule bound on `T` (with
     the `(32, 29)` exit split) plus the
     [DeepFull §3](Uniform2754WorkerThreeDeepFull.md#3-the-middle-part-of-the-exceptional-draws)
     `q / 512` intermediate-center exceptional spill bound
     `Pr[¬ T ∧ ∃ j ∈ [26, 36), deepAt j] ≤ middleSpill k q`.
  4. **`Pointwise.finalDate` (H3, 408 triples):** formalizing the history, frame,
     and pruning comparisons for `W k q * prob q (deepAt j k q)` on `29 ≤ q ≤ 45`,
     `36 ≤ j ≤ 43` (against `dateCap` via [DeepFinal](DeepFinal.md), or against
     replaced `HighTerminal2752` caps via
     [HighTerminal2752](Uniform2754WorkerThreeHighTerminal2752.md)).
