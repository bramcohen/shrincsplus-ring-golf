import ReaderQuarterShift2752
import ReaderForwardLeaves2752
import ReaderSourceObservation2752

/-! # Concrete selector product, `stripPrefix`-lifted `π`, `idle`, `rowCount`, and `decode_kernel` fiber transport (K2 / Risk #6)

Provides:
* `prodDraw`: product of two positive `Draw`s (`coinPosDraw × sfDraw`).
* `liftedPerm2752` and `liftedTab2752`: lifts `matchedPerm2752` on `Rows T a D R'`
  across `stripPrefix` onto `Rows T a D (Tp (min 4 (Q - 2)) × R')` without scrambling
  `gridPrefix` (`Trap A`).
* `tagRow_of_perm`, `obsHead_of_perm`, `idle_of_perm`, `rowCount_of_perm`: transports
  fresh `(tagRow_fresh, obsHead_fresh)` by `π'`, discharging `idle` on unusable copies
  and reindexing `rowCount` (`1.1.1.13.2`).
* `DecodedKernel` and `DecodedKernel.fiberEquiv`: packages `decode_kernel` (`R' := Fin N`)
  and supplies the per-table `Fin N` fiber bijection `{s // dec b h s = x} ≃ {s' // dec b h' s' = x}`
  whenever `K b h' x = K b h x` (`Trap D` for `K3`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open Uniform2752.Reader.KernelMatch
  (decode_kernel rowBase oldEligible matchedPerm2752 matchedPerm2752_spec
   matchedPerm2752_raw matchedPerm2752_coin matchedPerm2752_fresh_live)
open Uniform2752.Reader.SourceObservation (stripPrefix gridRow gridTag gridObs)
open scoped Classical BigOperators
noncomputable section

/-! ## 1. Product of positive `Draw`s (`prodDraw`) -/

/-- Product of two positive finite draws `d₁ × d₂`. -/
def prodDraw (d₁ d₂ : Draw) : Draw where
  I := d₁.I × d₂.I
  wt p := d₁.wt p.1 * d₂.wt p.2
  pos p := mul_pos (d₁.pos p.1) (d₂.pos p.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, d₂.total, mul_one]
    exact d₁.total

/-! ## 2. `stripPrefix`-lifted matching permutation (`Trap A`) -/

section LiftedPerm
variable {J Z : Type} [Fintype Z] [DecidableEq J]
  (F : J → Failures) (T : Tags J Z)
  (a : Adversary SignerLog.sub.sizes) (D : Finset Query)
  (Q : ℕ) (R' : Type) [Fintype R']
  (fresh' : Rows T a D R' → Bool)
  (same' : ∀ b l,
    Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ oldEligible F T a D R' e = l} =
    Fintype.card {e : Rows T a D R' // rowBase T a D R' e = b ∧ fresh' e = l})

/-- `π'` on `Rows T a D R'` lifted across `stripPrefix` onto `Rows T a D (Tp (min 4 (Q - 2)) × R')`
leaving the reserved `Tp (min 4 (Q - 2))` prefix untouched. -/
def liftedPerm2752 : Equiv.Perm (Rows T a D (Tp (min 4 (Q - 2)) × R')) :=
  (stripPrefix T a D Q R').trans
    ((Equiv.prodCongr (matchedPerm2752 F T a D R' fresh' same')
      (Equiv.refl (Tp (min 4 (Q - 2))))).trans
      (stripPrefix T a D Q R').symm)

theorem liftedPerm2752_row (e : Rows T a D (Tp (min 4 (Q - 2)) × R')) :
    (stripPrefix T a D Q R' (liftedPerm2752 F T a D Q R' fresh' same' e)).1 =
      matchedPerm2752 F T a D R' fresh' same' (stripPrefix T a D Q R' e).1 := by
  simp [liftedPerm2752]

theorem liftedPerm2752_prefix (e : Rows T a D (Tp (min 4 (Q - 2)) × R')) :
    (stripPrefix T a D Q R' (liftedPerm2752 F T a D Q R' fresh' same' e)).2 =
      (stripPrefix T a D Q R' e).2 := by
  simp [liftedPerm2752]

theorem liftedPerm2752_raw (e : Rows T a D (Tp (min 4 (Q - 2)) × R')) :
    (liftedPerm2752 F T a D Q R' fresh' same' e).2.1.1 = e.2.1.1 :=
  matchedPerm2752_raw F T a D R' fresh' same' (stripPrefix T a D Q R' e).1

theorem liftedPerm2752_coin (e : Rows T a D (Tp (min 4 (Q - 2)) × R')) :
    coinAt T a D (Tp (min 4 (Q - 2)) × R') (liftedPerm2752 F T a D Q R' fresh' same' e) =
      coinAt T a D (Tp (min 4 (Q - 2)) × R') e :=
  matchedPerm2752_coin F T a D R' fresh' same' (stripPrefix T a D Q R' e).1

/-- Transported `MemberTab` instance on `Member F T a D (Tp (min 4 (Q - 2)) × R')` induced by
`liftedPerm2752`. -/
def liftedMemberTab2752 :
    MemberTab (Member F T a D (Tp (min 4 (Q - 2)) × R')) D where
  tab u := (liftedPerm2752 F T a D Q R' fresh' same' u.val).2.2.1

/-- Coin-preserving embedding `Member F T a D (Tp (min 4 (Q - 2)) × R') ↪ Rows ...`
induced by `liftedPerm2752`, ready for `N4` `room_of_transport`. -/
def liftedMove2752 :
    Member F T a D (Tp (min 4 (Q - 2)) × R') ↪ Rows T a D (Tp (min 4 (Q - 2)) × R') where
  toFun u := liftedPerm2752 F T a D Q R' fresh' same' u.val
  inj' u v h := Subtype.ext ((liftedPerm2752 F T a D Q R' fresh' same').injective h)

theorem liftedMove2752_coin (u : Member F T a D (Tp (min 4 (Q - 2)) × R')) :
    coinAt T a D (Tp (min 4 (Q - 2)) × R') (liftedMove2752 F T a D Q R' fresh' same' u) =
      coinAt T a D (Tp (min 4 (Q - 2)) × R') u.val :=
  liftedPerm2752_coin F T a D Q R' fresh' same' u.val

/-! ## 3. Transported `(tagRow, obsHead)`, `idle_of_perm`, and `rowCount_of_perm` -/

def tagRow_of_perm (tagRow_fresh : Rows T a D R' → Option T.B) (e : Rows T a D R') : Option T.B :=
  tagRow_fresh (matchedPerm2752 F T a D R' fresh' same' e)

def obsHead_of_perm (obsHead_fresh : Rows T a D R' → Starts × DigTab)
    (e : Rows T a D R') : Starts × DigTab :=
  obsHead_fresh (matchedPerm2752 F T a D R' fresh' same' e)

/-- Unusable grid copies automatically receive `gridTag = none` (`idle`) when `tagRow_fresh`
returns `none` on `fresh' = false`. -/
theorem idle_of_perm {K V : Type} [Nonempty R']
    (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × R')))
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R')) D (Q - 6) → Half → Half → Tables D)
    (tagRow_fresh : Rows T a D R' → Option T.B)
    (hdead : ∀ e, fresh' e = false → tagRow_fresh e = none)
    (i : PairGrid (P.space (Q - 6)))
    (hnu : ¬ (P.expanded (Q - 6) back).usable i.1) :
    gridTag T a D Q R' P (tagRow_of_perm F T a D R' fresh' same' tagRow_fresh) i = none := by
  apply hdead
  have hspec := (matchedPerm2752_spec F T a D R' fresh' same' (gridRow T a D Q R' P i.1)).2
  rw [hspec, oldEligible, decide_eq_false_iff_not]
  exact hnu

/-- Reindexing by `π'` preserves exact empirical `(tagRow, obsHead)` counts on `Rows T a D R'`. -/
theorem rowCount_card_of_perm
    (tagRow_fresh : Rows T a D R' → Option T.B)
    (obsHead_fresh : Rows T a D R' → Starts × DigTab)
    (b : T.B) (r : Starts) (H : DigTab) :
    (univ.filter fun e : Rows T a D R' =>
      tagRow_of_perm F T a D R' fresh' same' tagRow_fresh e = some b ∧
      obsHead_of_perm F T a D R' fresh' same' obsHead_fresh e = (r, H)).card =
    (univ.filter fun e : Rows T a D R' =>
      tagRow_fresh e = some b ∧ obsHead_fresh e = (r, H)).card := by
  let π' := matchedPerm2752 F T a D R' fresh' same'
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨π' x.1, by
        have hx := (mem_filter.mp x.2).2
        exact mem_filter.mpr ⟨mem_univ _, hx⟩⟩
      invFun := fun y => ⟨π'.symm y.1, by
        have hy := (mem_filter.mp y.2).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [tagRow_of_perm, obsHead_of_perm, Equiv.apply_symm_apply]
        exact hy⟩
      left_inv := fun x => Subtype.ext (π'.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (π'.apply_symm_apply y.1) }

end LiftedPerm

/-! ## 4. `DecodedKernel` and per-table `Fin N` fiber bijection (`Trap D`) -/

section DecodedKernelSection
variable {B_ker X_ker : Type} [Fintype B_ker] [Fintype X_ker] {D : Finset Query}

/-- Packaged output of `N3` `decode_kernel` for a concrete rational kernel `K`. -/
structure DecodedKernel (K : B_ker → Tables D → X_ker → ℚ) where
  N : ℕ
  hN : 0 < N
  dec : B_ker → Tables D → Fin N → X_ker
  count : ∀ b h x, (Fintype.card {s : Fin N // dec b h s = x} : ℚ) = N * K b h x

/-- The current slot witnesses positive mass of its decoded value. -/
theorem DecodedKernel.weight_pos {K : B_ker → Tables D → X_ker → ℚ}
    (dk : DecodedKernel K) (b : B_ker) (h : Tables D) (j : Fin dk.N) :
    0 < K b h (dk.dec b h j) := by
  letI : Nonempty {s : Fin dk.N // dk.dec b h s = dk.dec b h j} := ⟨⟨j, rfl⟩⟩
  have pos : 0 < (Fintype.card {s : Fin dk.N // dk.dec b h s = dk.dec b h j} : ℚ) := by
    exact_mod_cast (Fintype.card_pos (α := {s : Fin dk.N // dk.dec b h s = dk.dec b h j}))
  rw [dk.count] at pos
  exact pos_of_mul_pos_left pos (Nat.cast_nonneg dk.N)

/-- Build `DecodedKernel K` from any nonnegative normalized rational kernel `K`. -/
def mkDecodedKernel (K : B_ker → Tables D → X_ker → ℚ)
    (nn : ∀ b h x, 0 ≤ K b h x) (one : ∀ b h, ∑ x, K b h x = 1) :
    DecodedKernel K :=
  let h := decode_kernel K nn one
  let N := Classical.choose h
  let hN := (Classical.choose_spec h).1
  let dec := Classical.choose (Classical.choose_spec h).2
  let hcnt := Classical.choose_spec (Classical.choose_spec h).2
  ⟨N, hN, dec, hcnt⟩

/-- Equal kernel weights give a bijection of decoder tickets, including for a changed payload. -/
def DecodedKernel.fiberEquivOfWeight {K : B_ker → Tables D → X_ker → ℚ} (dk : DecodedKernel K)
    (b : B_ker) (h h' : Tables D) (x x' : X_ker) (heq : K b h' x' = K b h x) :
    {s : Fin dk.N // dk.dec b h s = x} ≃ {s' : Fin dk.N // dk.dec b h' s' = x'} :=
  Fintype.equivOfCardEq (by
    apply Nat.cast_injective (R := ℚ)
    rw [dk.count b h x, dk.count b h' x', heq])

def DecodedKernel.fiberEquiv {K : B_ker → Tables D → X_ker → ℚ} (dk : DecodedKernel K)
    (b : B_ker) (h h' : Tables D) (x : X_ker) (heq : K b h' x = K b h x) :
    {s : Fin dk.N // dk.dec b h s = x} ≃ {s' : Fin dk.N // dk.dec b h' s' = x} :=
  dk.fiberEquivOfWeight b h h' x x heq

end DecodedKernelSection

#print axioms prodDraw
#print axioms liftedPerm2752_row
#print axioms liftedPerm2752_prefix
#print axioms liftedPerm2752_raw
#print axioms liftedPerm2752_coin
#print axioms liftedMove2752_coin
#print axioms idle_of_perm
#print axioms rowCount_card_of_perm
#print axioms DecodedKernel.weight_pos
#print axioms DecodedKernel.fiberEquivOfWeight
#print axioms DecodedKernel.fiberEquiv

end
end Uniform2752.Reader.ConcreteKernel
