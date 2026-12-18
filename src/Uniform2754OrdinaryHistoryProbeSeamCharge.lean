import Uniform2754OrdinaryHistoryProbeSeamModel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Sparse (oneBill)
variable {I X : Type} [Fintype I] {p : X → Path} {w : Path} {U : I → Finset X}
  {A : I → Bool → ℚ} {R : Finset Point} {D : ℚ}

/-- Every owner but one uses a nonnegative mixture. The additional owner
    can use any nonnegative tariffs, even if D times its active rate exceeds
    its total charge. -/
theorem chargeOne (h : ∀ i,Law p w (U i) (A i))
    {V : Finset X} {B : Bool → ℚ} (v : Law p w V B)
    (hd : 0<D) (cover : R.card ≤ D)
    (front : ∀ s ∈ R,frontier w s.1.val s.2)
    (M : I → ℚ) (mass : ∀ i,A i false ≤ M i) (enough : ∀ i,D*A i true ≤ M i)
    (fee : Report R → (I → Report R) → ℚ)
    (f0 : ∀ x a,0 ≤ fee x a)
    (growth : ∀ q x y,(∀ i,x i = none ∨ x i = y i) → fee q x ≤ fee q y)
    (more : ∀ x a,fee none a ≤ fee x a) :
    (∑ x,frequency R p V x * ∑ y,fee x y * ∏ i,frequency R p (U i) (y i)) ≤
    (∏ i,M i) * ∑ a : I → Bool,
      oneBill none (model R D) (B false) (D*B true) fee a *
      ∏ i,Sparse.chooseP (D*A i true/M i) (a i) := by
  let z := fun i => D*A i true/M i
  have m0 (i : I) : 0 ≤ M i := ((h i).base.low false).trans (mass i)
  have a0 (i : I) : 0 ≤ D*A i true := mul_nonneg hd.le ((h i).base.low true)
  have z0 (i : I) : 0 ≤ z i := div_nonneg (a0 i) (m0 i)
  have z1 (i : I) : z i ≤ 1 := by
    by_cases e : M i=0
    · simp [z,e]
    exact (div_le_iff₀ (lt_of_le_of_ne (m0 i) (Ne.symm e))).mpr (by simpa using enough i)
  have eq (i : I) : M i * z i = D*A i true := by
    by_cases e : M i=0
    · rw [e,zero_mul]
      exact le_antisymm (a0 i) ((enough i).trans e.le)
    exact mul_div_cancel₀ _ e
  refine Sparse.oneMore none (model R D) z M (fun i => frequency R p (U i)) fee
    (modelLow hd cover) (modelMass _ _) z0 z1 ?_ ?_ ?_ f0 growth
    (frequency R p V) (B false) (D*B true) ?_ ?_ (modelCap v hd front) more
  · intro i x
    unfold frequency
    positivity
  · intro i
    rw [freqTotal]
    exact (h i).mass.trans (mass i)
  · intro i x hx
    rw [←mul_assoc,eq]
    exact modelCap (h i) hd front x hx
  · intro x
    unfold frequency
    positivity
  rw [freqTotal]
  exact v.mass
#print axioms chargeOne
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
