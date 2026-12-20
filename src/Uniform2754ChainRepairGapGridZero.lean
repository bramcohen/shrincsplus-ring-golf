import Uniform2754ChainRepairGapGridInvoice

/-! The empty side of a gap at either boundary uses the initial value 2^448.
All tile prices and the base product are nonnegative under the grid hypotheses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem sideSpan {t : Tile} (ok : sides.allowed t) :
    0 ≤ sides.left t ∧ sides.left t < 2048 ∧ 0 < sides.right t ∧ sides.right t ≤ 2048 := by
  obtain ⟨j,z⟩ := t
  change j < 11 ∧ 0 ≤ z ∧ z ≤ size j at ok
  have eq : 2*size j*size (11-j-1) = 2048 := by
    rw [mul_assoc,← size_add,show j+(11-j-1)=10 by omega]
    rfl
  have pos := size_pos (11-j-1)
  have lo := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*z+1 by omega) (by omega : 0 ≤ size (11-j-1))
  have hi := Int.mul_lt_mul_of_pos_right (show 2*z-1 < 2*size j by omega) pos
  simp only [sides,Cover.L,Cover.R,show size 11 = 2048 by decide]
  omega

theorem SidePrice.empty {D : Band Tile} (g : ℤ) (p : Tile → ℚ) (h : ∀ t, ¬ D.allowed t) :
    SidePrice D g 0 p (2^448) := by
  refine ⟨∅,p,fun _ _ => 1,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun t a => (h t a).elim
  · exact fun t a => (h t a).elim
  · simp
  · intros; exact zero_le_one
  · intros; exact le_rfl
  · intro l r _ _ hr hs
    omega
  · simp
  · exact fun _ _ => le_rfl
  · rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

theorem frontZero (g : ℤ) (p : Tile → ℚ) : SidePrice (front 0) g 0 p (2^448) :=
  SidePrice.empty _ _ fun _ h => not_lt.mpr h.2 (sideSpan h.1).2.2.1

theorem backZero (g : ℤ) (p : Tile → ℚ) :
    SidePrice (back (2048-g) g) g 0 p (2^448) := by
  apply SidePrice.empty
  intro t h
  have bound := (sideSpan h.1).2.1
  have q : 2048-sides.left t ≤ 2048-(2048-g)-g := h.2
  omega

variable {g : ℤ} {a : ℕ} {D o x : ℚ} {V : ℕ → ℚ}

private theorem supplementNN (hd : 1 ≤ D) (hx : ∀ i < a, 0 ≤ 1+x*V i) {z : Spot}
    (hz : z ∈ slotsHere g a) :
    0 ≤ Grouped.supplement ⟨a,g,0,[]⟩ D x V z :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hd)) (hx _ ((slotsMem z).mp hz).1)

theorem gridBaseNN (hd : 1 ≤ D) (ho : 0 ≤ o) (hx : ∀ i < a, 0 ≤ 1+x*V i) :
    0 ≤ gridBase g a D o x V :=
  prod_nonneg fun _ hz => add_nonneg zero_le_one (mul_nonneg ho (supplementNN hd hx hz))

theorem gridFeeNN (hd : 1 ≤ D) (ho : 0 ≤ o) (hx : ∀ i < a, 0 ≤ 1+x*V i)
    (e y : ℤ) (t : Tile) : 0 ≤ gridFee e g a D o x V y t := by
  refine mul_nonneg (add_nonneg (GapEdges.aliasNN t)
    (mul_nonneg ho (zero_le_one.trans (GapEdges.edgePos t)))) ?_
  refine add_nonneg zero_le_one (sum_nonneg fun z hz => ?_)
  have pos := supplementNN hd hx hz
  exact div_nonneg (mul_nonneg (followNN _ _ _ _) pos) (add_nonneg zero_le_one (mul_nonneg ho pos))

#print axioms frontZero
#print axioms backZero
#print axioms gridBaseNN
#print axioms gridFeeNN
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
