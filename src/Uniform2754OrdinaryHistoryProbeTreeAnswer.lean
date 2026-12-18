import Uniform2754OrdinaryHistoryProbeTreeBasis
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def answers (n r : ℕ) (a g : Wire → ℚ) :=
  ∑ k ∈ range (r+1),run n k (fun w => changeBasis (a w) r k * g w)

theorem priced (n r : ℕ) (a g : Wire → ℚ) (f : SetOfPaths → ℚ)
    (cost : ∀ x ∈ all n,f (paths x) = (a (wire x) - (banned x).card)^r * g (wire x)) :
    (∑ U ∈ (words n).powerset,(-1:ℚ)^U.card * f U) = answers n r a g := by
  rw [signed,answers,runEq]
  simp only [aggregate,unit,single]
  rw [sum_comm (s:=range (r+1))]
  apply sum_congr rfl
  intro x hx
  rw [cost x hx,banCount,truncated,sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  ring
#print axioms priced
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
