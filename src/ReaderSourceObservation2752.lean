import SignLogInstalledGridCarrier2752
import Uniform2752ReaderPartialAssembly2752

/-! # Grid observation count and suffix-bill bridge on `PairGrid (P.space (Q - 6))` (N7 / Risk #6)

Provides:
* `tape_split_add`, `joinTape`, `tapeSplitEquiv`, `joinTape_tail`: exact `ℕ` tape split
  `min 4 (Q - 2) + (Q - 6) = Q - 2` combining the reserved prefix `Tp (min 4 (Q - 2))`
  with the expanded suffix `Tp (Q - 6)` into `Uniform2754.Compiler.Tape (Q - 2)`.
* `atomLaw_point`: point probability factorization of `atomLaw q g dd`.
* `observation_count` and `observation_count_le`: exact rational empirical `(tag, obs)`
  count on `PairGrid (P.space (Q - 6))` cancelling `Tables D × P.spare × Half × Half`
  and discharging `BoundsOpenHypotheses.atomCount` (`1.1.1.13.2.2.7`).
* `suffix_bill`: bridges per-copy `(fee, η)` to `ServiceTag.bill`, matching
  `BoundsOpenHypotheses.localPay`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.SourceObservation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2754.Digest (Answer)
open Short2755.Windows (castQ)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Stopped (Game config erun signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab Salt tab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (PairGrid ReaderAtom atomLaw gameAt optionsAt Slot ServiceTag Suffix)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp ind)
open _root_.Uniform2752.Reader.Prep (Tags)
open scoped Classical ENNReal BigOperators
noncomputable section

/-! ## 1. Exact `ℕ` tape split `min 4 (Q - 2) + (Q - 6) = Q - 2` -/

theorem tape_split_add (Q : ℕ) : min 4 (Q - 2) + (Q - 6) = Q - 2 := by
  omega

/-- Concatenate the reserved prefix `Tp (min 4 (Q - 2))` and the expanded suffix `Tp (Q - 6)`
into a full reader tape of length `Q - 2`. -/
def joinTape (Q : ℕ) (p : Tp (min 4 (Q - 2))) (s : Tp (Q - 6)) :
    Uniform2754.Compiler.Tape (Q - 2) :=
  fun i =>
    if h : i.val < min 4 (Q - 2) then
      p ⟨i.val, h⟩
    else
      s ⟨i.val - min 4 (Q - 2), by omega⟩

/-- Exact equivalence between split `(prefix, suffix)` tapes and `Tape (Q - 2)`. -/
def tapeSplitEquiv (Q : ℕ) :
    Tp (min 4 (Q - 2)) × Tp (Q - 6) ≃ Uniform2754.Compiler.Tape (Q - 2) where
  toFun x := joinTape Q x.1 x.2
  invFun d :=
    (fun i => d ⟨i.val, by omega⟩,
     fun j => d ⟨min 4 (Q - 2) + j.val, by omega⟩)
  left_inv := by
    rintro ⟨p, s⟩
    ext i
    · simp only [joinTape, dif_pos i.isLt]
    · have hnot : ¬ (min 4 (Q - 2) + i.val < min 4 (Q - 2)) := by omega
      simp only [joinTape, dif_neg hnot]
      exact congrArg s (Fin.ext (by omega))
  right_inv := by
    intro d
    funext i
    by_cases h : i.val < min 4 (Q - 2)
    · simp only [joinTape, dif_pos h]
    · simp only [joinTape, dif_neg h]
      exact congrArg d (Fin.ext (by omega))

theorem joinTape_tail (Q : ℕ) (hQ : 6 ≤ Q) (p : Tp (min 4 (Q - 2))) (s : Tp (Q - 6)) :
    Suffix.tailTape (joinTape Q p s) = fun j : Fin ((Q - 2) - 4) => s ⟨j.val, by omega⟩ := by
  funext j
  have hmin : min 4 (Q - 2) = 4 := by omega
  have hnot : ¬ (4 + j.val < min 4 (Q - 2)) := by omega
  simp only [Suffix.tailTape, Suffix.idx, joinTape, dif_neg hnot]
  exact congrArg s (Fin.ext (by omega))

/-! ## 2. Point probability factorization of `atomLaw` -/

theorem atomLaw_point {q : ℕ} (g : Game Answer) (dd : ProbComp (Option Answer))
    (y : ReaderAtom q) :
    Pr[= y | atomLaw q g dd] =
      Pr[= y.1 | tab (fun _ : Message => (config g).r0Dist)] *
      Pr[= y.2.1 | tab (fun _ : Salt × Message => dd)] *
      (Fintype.card (Uniform2754.Compiler.Tape q) : ℝ≥0∞)⁻¹ := by
  rcases y with ⟨r, H, d⟩
  unfold atomLaw
  rw [probOutput_bind_eq_tsum, tsum_eq_single r]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single H]
    · rw [probOutput_bind_eq_tsum, tsum_eq_single d]
      · rw [Short2755.Primary.RootGame.Counter92.uniform,
          @probOutput_uniformSample _
            (SampleableType.ofFintype (Uniform2754.Compiler.Tape q))]
        simp [probOutput_pure, mul_assoc]
      · intro d' hd'
        simp [probOutput_pure, Ne.symm hd']
    · intro H' hH'
      rw [probOutput_bind_eq_tsum]
      simp [probOutput_pure, Ne.symm hH']
  · intro r' hr'
    rw [probOutput_bind_eq_tsum]
    refine tsum_eq_zero fun H' => ?_
    rw [probOutput_bind_eq_tsum]
    simp [probOutput_pure, Ne.symm hr']

/-! ## 3. Exact `observation_count` on `PairGrid (P.space (Q - 6))` -/

section ObservationCount
variable {J Z K V : Type} [Fintype Z] [DecidableEq J]
  (F : J → Failures) (T : Tags J Z)
  (a : Adversary SignerLog.sub.sizes) (D : Finset Query)
  (Q : ℕ) (R' : Type) [Fintype R'] [Nonempty R']
  (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × R')))

/-- Separate the reserved `Tp (min 4 (Q - 2))` prefix from `Rows T a D (Tp (min 4 (Q - 2)) × R')`. -/
def stripPrefix :
    Rows T a D (Tp (min 4 (Q - 2)) × R') ≃ Rows T a D R' × Tp (min 4 (Q - 2)) where
  toFun e := ((e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.2), e.2.2.2.2.1)
  invFun x := (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, (x.2, x.1.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying row in `Rows T a D R'` extracted from `ω : P.space (Q - 6)`. -/
def gridRow (ω : P.space (Q - 6)) : Rows T a D R' :=
  (stripPrefix T a D Q R' (P.flatten (Q - 6) ω).1.1).1

/-- Reserved prefix tape extracted from `ω : P.space (Q - 6)`. -/
def gridPrefix (ω : P.space (Q - 6)) : Tp (min 4 (Q - 2)) :=
  (stripPrefix T a D Q R' (P.flatten (Q - 6) ω).1.1).2

/-- Expanded suffix tape extracted from `ω : P.space (Q - 6)`. -/
def gridSuffix (ω : P.space (Q - 6)) : Tp (Q - 6) :=
  (P.flatten (Q - 6) ω).1.2.2

/-- Combined `PairGrid (P.space (Q - 6))` equivalence exposing `(row, fullTape, auxFactors)`. -/
def pairGridEquiv :
    PairGrid (P.space (Q - 6)) ≃
      Rows T a D R' × Uniform2754.Compiler.Tape (Q - 2) ×
        (Tables D × P.spare × Fin (2 ^ 128) × Fin (2 ^ 128)) where
  toFun i :=
    let x := P.flatten (Q - 6) i.1
    let r := stripPrefix T a D Q R' x.1.1
    (r.1, joinTape Q r.2 x.1.2.2, (x.1.2.1, x.2, i.2.1, i.2.2))
  invFun y :=
    let ts := (tapeSplitEquiv Q).symm y.2.1
    let row := (stripPrefix T a D Q R').symm (y.1, ts.1)
    ((P.flatten (Q - 6)).symm ((row, y.2.2.1, ts.2), y.2.2.2.1),
      y.2.2.2.2.1, y.2.2.2.2.2)
  left_inv := by
    rintro ⟨ω, a', s'⟩
    dsimp only
    have hts : (tapeSplitEquiv Q).symm (joinTape Q
        (stripPrefix T a D Q R' (P.flatten (Q - 6) ω).1.1).2
        (P.flatten (Q - 6) ω).1.2.2) =
        ((stripPrefix T a D Q R' (P.flatten (Q - 6) ω).1.1).2,
         (P.flatten (Q - 6) ω).1.2.2) :=
      (tapeSplitEquiv Q).symm_apply_apply _
    rw [hts]
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨e, d, ⟨tab, sp, a', s'⟩⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]
    have hjoin : joinTape Q ((tapeSplitEquiv Q).symm d).1 ((tapeSplitEquiv Q).symm d).2 = d :=
      (tapeSplitEquiv Q).apply_symm_apply d
    rw [hjoin]

/-- Tag assignment on `PairGrid (P.space (Q - 6))` lifted from a row-level tag map. -/
def gridTag (tagRow : Rows T a D R' → Option T.B) (i : PairGrid (P.space (Q - 6))) :
    Option T.B :=
  tagRow (gridRow T a D Q R' P i.1)

/-- Reader atom observation on `PairGrid (P.space (Q - 6))` combining row-level `(Starts, DigTab)`
with the concatenated `(prefix, suffix)` tape of length `Q - 2`. -/
def gridObs (obsHead : Rows T a D R' → Starts × DigTab) (i : PairGrid (P.space (Q - 6))) :
    ReaderAtom (Q - 2) :=
  let h := obsHead (gridRow T a D Q R' P i.1)
  (h.1, h.2, joinTape Q (gridPrefix T a D Q R' P i.1) (gridSuffix T a D Q R' P i.1))

/-- Exact `(tag, obs)` empirical count on `PairGrid (P.space (Q - 6))` from row-level
`(tagRow, obsHead)` counts (`1.1.1.13.2.2.7`). -/
theorem observation_count
    (zSlots : Option T.B → Slot (Q - 2))
    (hu : ∀ k, T.live k → usable (F k))
    (tagRow : Rows T a D R' → Option T.B)
    (obsHead : Rows T a D R' → Starts × DigTab)
    (rowCount : ∀ b (r : Starts) (H : DigTab),
      castQ ((((univ.filter fun e : Rows T a D R' =>
        tagRow e = some b ∧ obsHead e = (r, H)).card : ℚ) /
        (Fintype.card (Rows T a D R') : ℚ))) =
      castQ (T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt F T Q zSlots hu b)).r0Dist)] *
        Pr[= H | tab (fun _ : Salt × Message => optionsAt F T Q zSlots b)])
    (hRows : 0 < Fintype.card (Rows T a D R'))
    (b : T.B) (y : ReaderAtom (Q - 2)) :
    castQ ((((univ.filter fun i : PairGrid (P.space (Q - 6)) =>
        gridTag T a D Q R' P tagRow i = some b).filter
      fun i => gridObs T a D Q R' P obsHead i = y).card : ℚ) /
      ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128))) =
    castQ (T.w b) * Pr[= y | atomLaw (Q - 2)
      (gameAt F T Q zSlots hu b) (optionsAt F T Q zSlots b)] := by
  rcases y with ⟨r, H, d⟩
  let eqv := pairGridEquiv T a D Q R' P
  let Aux := Tables D × P.spare × Fin (2 ^ 128) × Fin (2 ^ 128)
  have hAuxPos : 0 < Fintype.card Aux := by
    haveI : Nonempty P.spare := P.hasSpare
    exact Fintype.card_pos
  have hTapePos : 0 < Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) := Fintype.card_pos
  -- Numerator cardinality via `pairGridEquiv`
  let S_grid := (univ.filter fun i : PairGrid (P.space (Q - 6)) =>
      gridTag T a D Q R' P tagRow i = some b).filter
    fun i => gridObs T a D Q R' P obsHead i = (r, H, d)
  let S_row := univ.filter fun e : Rows T a D R' => tagRow e = some b ∧ obsHead e = (r, H)
  have hnum : S_grid.card = S_row.card * Fintype.card Aux := by
    have hbij : S_grid.card =
        Fintype.card {x : Rows T a D R' × Uniform2754.Compiler.Tape (Q - 2) × Aux //
          (tagRow x.1 = some b ∧ obsHead x.1 = (r, H)) ∧ x.2.1 = d} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun i => ⟨eqv i.1, by
            have hi := mem_filter.mp i.2
            have hi1 := (mem_filter.mp hi.1).2
            have hi2 := hi.2
            refine ⟨⟨hi1, ?_⟩, ?_⟩
            · exact Prod.ext (congrArg Prod.fst hi2) (congrArg (fun u => u.2.1) hi2)
            · exact congrArg (fun u => u.2.2) hi2⟩
          invFun := fun x => ⟨eqv.symm x.1, by
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · have h1 : eqv (eqv.symm x.1) = x.1 := eqv.apply_symm_apply x.1
              have hrow : gridRow T a D Q R' P (eqv.symm x.1).1 = x.1.1 :=
                congrArg Prod.fst h1
              simpa [gridTag, hrow] using x.2.1.1
            · have h1 : eqv (eqv.symm x.1) = x.1 := eqv.apply_symm_apply x.1
              have hrow : gridRow T a D Q R' P (eqv.symm x.1).1 = x.1.1 :=
                congrArg Prod.fst h1
              have htape : joinTape Q (gridPrefix T a D Q R' P (eqv.symm x.1).1)
                  (gridSuffix T a D Q R' P (eqv.symm x.1).1) = x.1.2.1 :=
                congrArg (fun u => u.2.1) h1
              simp only [gridObs, hrow, htape, x.2.1.2, x.2.2]⟩
          left_inv := fun i => Subtype.ext (eqv.symm_apply_apply i.1)
          right_inv := fun x => Subtype.ext (eqv.apply_symm_apply x.1) }
    rw [hbij]
    have hsplit : {x : Rows T a D R' × Uniform2754.Compiler.Tape (Q - 2) × Aux //
        (tagRow x.1 = some b ∧ obsHead x.1 = (r, H)) ∧ x.2.1 = d} ≃
        {e : Rows T a D R' // tagRow e = some b ∧ obsHead e = (r, H)} × Aux :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2.2)
        invFun := fun y => ⟨(y.1.1, d, y.2), ⟨y.1.2, rfl⟩⟩
        left_inv := by
          rintro ⟨⟨e, t, m⟩, ⟨h1, rfl⟩⟩
          rfl
        right_inv := by
          rintro ⟨⟨e, h1⟩, m⟩
          rfl }
    rw [Fintype.card_congr hsplit, Fintype.card_prod, Fintype.card_subtype]
  -- Denominator cardinality via `pairGridEquiv`
  have hden : (Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128) =
      (Fintype.card (Rows T a D R') : ℚ) *
        (Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) : ℚ) *
        (Fintype.card Aux : ℚ) := by
    have hcard : Fintype.card (PairGrid (P.space (Q - 6))) =
        Fintype.card (Rows T a D R') *
          Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) *
          Fintype.card Aux := by
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have hpg : Fintype.card (PairGrid (P.space (Q - 6))) =
        Fintype.card (P.space (Q - 6)) * (2 ^ 128 * 2 ^ 128) := by
      change Fintype.card (P.space (Q - 6) × Fin (2 ^ 128) × Fin (2 ^ 128)) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hnat : Fintype.card (P.space (Q - 6)) * (2 ^ 128 * 2 ^ 128) =
        Fintype.card (Rows T a D R') *
          Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) *
          Fintype.card Aux := hpg.symm.trans hcard
    exact_mod_cast hnat
  -- Cancel `Fintype.card Aux` and factor out `(Fintype.card (Tape (Q - 2)))⁻¹`
  have hAuxNe : (Fintype.card Aux : ℚ) ≠ 0 := by exact_mod_cast hAuxPos.ne'
  have hRowsNe : (Fintype.card (Rows T a D R') : ℚ) ≠ 0 := by exact_mod_cast hRows.ne'
  have hTapeNe : (Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) : ℚ) ≠ 0 := by
    exact_mod_cast hTapePos.ne'
  have hq : (S_grid.card : ℚ) /
      ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) =
      ((S_row.card : ℚ) / (Fintype.card (Rows T a D R') : ℚ)) *
        (Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) : ℚ)⁻¹ := by
    rw [hnum, hden, Nat.cast_mul]
    field_simp [hAuxNe, hRowsNe, hTapeNe]
  change castQ ((S_grid.card : ℚ) /
      ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128))) = _
  rw [hq]
  have hnn1 : 0 ≤ ((S_row.card : ℚ) / (Fintype.card (Rows T a D R') : ℚ)) := by positivity
  have hcast : castQ (((S_row.card : ℚ) / (Fintype.card (Rows T a D R') : ℚ)) *
      (Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) : ℚ)⁻¹) =
      castQ ((S_row.card : ℚ) / (Fintype.card (Rows T a D R') : ℚ)) *
        (Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) : ℝ≥0∞)⁻¹ := by
    unfold castQ
    rw [Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hnn1),
      Rat.cast_inv, Rat.cast_natCast,
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < Fintype.card (Uniform2754.Compiler.Tape (Q - 2)) by
        exact_mod_cast hTapePos),
      ENNReal.ofReal_natCast]
  rw [hcast, rowCount b r H, atomLaw_point]
  simp only [mul_assoc]

/-- Inequality form matching `BoundsOpenHypotheses.atomCount`. -/
theorem observation_count_le
    (zSlots : Option T.B → Slot (Q - 2))
    (hu : ∀ k, T.live k → usable (F k))
    (tagRow : Rows T a D R' → Option T.B)
    (obsHead : Rows T a D R' → Starts × DigTab)
    (rowCount : ∀ b (r : Starts) (H : DigTab),
      castQ ((((univ.filter fun e : Rows T a D R' =>
        tagRow e = some b ∧ obsHead e = (r, H)).card : ℚ) /
        (Fintype.card (Rows T a D R') : ℚ))) =
      castQ (T.w b) *
        Pr[= r | tab (fun _ : Message => (config (gameAt F T Q zSlots hu b)).r0Dist)] *
        Pr[= H | tab (fun _ : Salt × Message => optionsAt F T Q zSlots b)])
    (hRows : 0 < Fintype.card (Rows T a D R'))
    (b : T.B) (y : ReaderAtom (Q - 2)) :
    castQ ((((univ.filter fun i : PairGrid (P.space (Q - 6)) =>
        gridTag T a D Q R' P tagRow i = some b).filter
      fun i => gridObs T a D Q R' P obsHead i = y).card : ℚ) /
      ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128))) ≤
    castQ (T.w b) * Pr[= y | atomLaw (Q - 2)
      (gameAt F T Q zSlots hu b) (optionsAt F T Q zSlots b)] :=
  (observation_count F T a D Q R' P zSlots hu tagRow obsHead rowCount hRows b y).le

end ObservationCount

section TagCoverage

private theorem castQ_sum_nonneg {α : Type} [Fintype α] (f : α → ℚ) (h : ∀ a, 0 ≤ f a) :
    castQ (∑ a, f a) = ∑ a, castQ (f a) := by
  unfold castQ
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ => Rat.cast_nonneg.mpr (h a))]

/-- Exact tag and atom counts cover all usable copies when unusable copies are idle. -/
theorem unusable_of_exact_tag_counts {X B Y : Type}
    [Fintype X] [Nonempty X] [Fintype B] [Fintype Y]
    (tag : X → Option B) (obs : X → Y) (Usable : X → Prop)
    (loss : ℚ) (w : B → ℚ) (law : B → ProbComp Y)
    (w0 : ∀ b, 0 ≤ w b) (total : (∑ b, w b) = 1 - loss)
    (dead : ∀ x, ¬ Usable x → tag x = none)
    (count : (Fintype.card {x // ¬ Usable x} : ℚ) = loss * Fintype.card X)
    (atoms : ∀ b y,
      castQ ((((univ.filter fun x => tag x = some b).filter
        fun x => obs x = y).card : ℚ) / Fintype.card X) =
      castQ (w b) * Pr[= y | law b]) :
    ∀ x, tag x = none → ¬ Usable x := by
  let N : ℚ := Fintype.card X
  let tagged := univ.filter fun x => tag x ≠ none
  let live := univ.filter Usable
  let bin (b : B) (y : Y) := (univ.filter fun x => tag x = some b).filter fun x => obs x = y
  let mass (b : B) (y : Y) : ℚ := (bin b y).card / N
  have hN : 0 < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have partition : tagged.card = ∑ b, ∑ y, (bin b y).card := by
    have empty : tagged.filter (fun x => tag x = none) = ∅ := by
      ext x
      simp [tagged]
    rw [card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _),
      Fintype.sum_option, empty, card_empty, zero_add]
    refine sum_congr rfl fun b _ => ?_
    have same : tagged.filter (fun x => tag x = some b) = univ.filter (fun x => tag x = some b) := by
      ext x
      simp only [tagged, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hx => ⟨by simp [hx], hx⟩⟩
    rw [same]
    exact card_eq_sum_card_fiberwise (f := obs) (t := univ) (fun _ _ => mem_univ _)
  have mass_nn (b : B) (y : Y) : 0 ≤ mass b y := by unfold mass; positivity
  have sum_mass : (∑ b, ∑ y, mass b y) = (tagged.card : ℚ) / N := by
    simp only [mass, ← sum_div, ← Nat.cast_sum, ← partition]
  have law_total (b : B) : (∑ y, Pr[= y | law b]) = 1 := by
    simpa only [expectedValue_def, tsum_fintype, one_mul, mul_one] using (ev_const (law b) (1 : ℝ≥0∞))
  have cast_mass : castQ ((tagged.card : ℚ) / N) = castQ (1 - loss) := by
    rw [← sum_mass, castQ_sum_nonneg _ (fun b => sum_nonneg fun y _ => mass_nn b y)]
    have hbin (b : B) (y : Y) : castQ (mass b y) = castQ (w b) * Pr[= y | law b] := atoms b y
    calc
      _ = ∑ b, ∑ y, castQ (mass b y) := sum_congr rfl fun b _ => castQ_sum_nonneg _ (mass_nn b)
      _ = ∑ b, castQ (w b) := by simp_rw [hbin, ← mul_sum, law_total, mul_one]
      _ = _ := by rw [← castQ_sum_nonneg w w0, total]
  have loss_nn : 0 ≤ 1 - loss := by
    rw [← total]
    exact sum_nonneg fun b _ => w0 b
  have hmass_nn : 0 ≤ (tagged.card : ℚ) / N := by positivity
  have eq := congrArg ENNReal.toReal cast_mass
  unfold castQ at eq
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hmass_nn),
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr loss_nn)] at eq
  have hmass : (tagged.card : ℚ) / N = 1 - loss := by exact_mod_cast eq
  have tagCard : (tagged.card : ℚ) = (1 - loss) * N := (div_eq_iff (ne_of_gt hN)).mp hmass
  have liveSub : live.card = Fintype.card {x // Usable x} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [live]))
  have splitCard : Fintype.card {x // Usable x} + Fintype.card {x // ¬ Usable x} = Fintype.card X := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl Usable)
  have splitQ : (live.card : ℚ) + (Fintype.card {x // ¬ Usable x} : ℚ) = N := by
    rw [liveSub]
    exact_mod_cast splitCard
  have liveCard : (live.card : ℚ) = (1 - loss) * N := by
    rw [count] at splitQ
    linear_combination splitQ
  have equalCard : tagged.card = live.card := by exact_mod_cast (tagCard.trans liveCard.symm)
  have sub : tagged ⊆ live := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, by_contra fun h => (mem_filter.mp hx).2 (dead x h)⟩
  have same := eq_of_subset_of_card_le sub equalCard.ge
  intro x hx hUsable
  have ht : x ∈ tagged := by
    rw [same]
    exact mem_filter.mpr ⟨mem_univ x, hUsable⟩
  exact (mem_filter.mp ht).2 hx

#print axioms unusable_of_exact_tag_counts

end TagCoverage

/-! ## 4. Suffix-bill bridge (`suffix_bill`) -/

/-- Bridges per-copy `(fee, η)` to `ServiceTag.bill`, discharging `BoundsOpenHypotheses.localPay`
whenever `fee` is bounded by `suffixFee` and `η` implies `signal ∨ suffixHit`. -/
theorem suffix_bill {q : ℕ} (s : ServiceTag q) (g : Game Answer) (u : ReaderAtom q)
    (fee : ℚ) (η : Prop)
    (hfee : castQ fee ≤
      s.suffixFee u.2.2
        { (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2 ^ 40) emptyCore).1 with
          otherBad := false })
    (hη : η →
      signal g (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2 ^ 40) emptyCore).1 ∨
      s.suffixHit u.2.2
        { (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2 ^ 40) emptyCore).1 with
          otherBad := false }) :
    castQ (fee + ind η) ≤ s.bill g u := by
  unfold ServiceTag.bill ServiceTag.terminalPay
  dsimp only
  have hadd : castQ (fee + ind η) ≤ castQ fee + castQ (ind η) := by
    unfold castQ
    rw [Rat.cast_add]
    exact ENNReal.ofReal_add_le
  have hind : castQ (ind η) ≤
      if signal g (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2 ^ 40) emptyCore).1 ∨
        s.suffixHit u.2.2
          { (erun (config g) u.1 u.2.1 (s.player u.2.2) q (2 ^ 40) emptyCore).1 with
            otherBad := false }
      then (1 : ℝ≥0∞) else 0 := by
    unfold ind castQ
    by_cases h : η
    · rw [if_pos h, if_pos (hη h)]
      simp
    · rw [if_neg h]
      simp
  exact hadd.trans ((add_comm _ _).le.trans (add_le_add hind hfee))

#print axioms tape_split_add
#print axioms joinTape_tail
#print axioms atomLaw_point
#print axioms observation_count
#print axioms observation_count_le
#print axioms suffix_bill

end
end Uniform2752.Reader.SourceObservation
