import Uniform2754OrdinaryHistoryProbeShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


def discountPoint (i : Fin 9) : ℚ :=
  (![17780,91324,214309,371933,545187,713176,855634,955367,1000000] i : ℚ)/1000000
def shareWeight (i : Fin 9) : ℚ :=
  (![45358,100277,143194,168847,174137,158422,123595,73828,12346] i : ℚ)/1000000

def shareApprox (m : ℕ) := ∑ i : Fin 9,shareWeight i * discountPoint i ^ m

set_option maxHeartbeats 18000000 in
theorem nodeBound : ∀ i : Fin 28,reciprocalHits i.val ≤ shareApprox i.val ∧
    shareApprox i.val ≤ (10001/10000)*reciprocalHits i.val := by decide +kernel

theorem nodePos : ∀ i : Fin 9,0 ≤ shareWeight i ∧ 0 ≤ discountPoint i ∧ discountPoint i ≤ 1 := by
  decide +kernel

#print axioms nodeBound
#print axioms nodePos
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
