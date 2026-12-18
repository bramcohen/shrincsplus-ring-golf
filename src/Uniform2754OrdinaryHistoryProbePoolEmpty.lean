import Uniform2754OrdinaryHistoryProbePoolRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


variable {J N X : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    {p : X → Path} {v : J → ℚ} {r : Routing J} {d : Targets J}
    (j0 : J) (a : Aligned d v r) (tot : ∑ j,v j=1)
    (m : SampleIndex → ℚ) (C : ∀ t,N → Center.Row p (target d t))
    (mass : ∀ t,m t * Center.total (C t)=scale (Fintype.card N))
include a tot mass


include j0
theorem centersAlone (low : ∀ j,0≤v j) (pos : ∀ t,0 ≤ m t)
    (size : Fintype.card N ≤ 78) :
    (∑ z : SampleIndex × (N → Rim.Draw J), (m z.1 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool (C z.1),if Center.suffix (routed r z.1)
        (fun u => (z.2 u).1) (fun u => (z.2 u).2)
        p (target d z.1) x [] then (1:ℚ) else 0) ≤ RimArithmetic.transfer (Fintype.card N) 0 := by
  refine le_trans ?_ (sampleRate j0 a tot m C mass 0 size).le
  simp only [atRate,List.replicate_zero,Signed.mix]
  apply sum_le_sum
  intro z _
  simp only [mul_assoc,←mul_sum]
  have zero : 0 ≤ m z.1 * Rim.drawMass v z.2 :=
    mul_nonneg (pos _) (by unfold Rim.drawMass; apply prod_nonneg; intro i _; exact div_nonneg (low _) (by norm_num))
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero
  rw [mul_sum]
  exact Center.price (I:=Unit) v (routed r z.1) (twoMenu (target d z.1))
    (fun u => (z.2 u).1) (fun u => (z.2 u).2) (twoNeed _) low (C z.1) []

#print axioms centersAlone
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
