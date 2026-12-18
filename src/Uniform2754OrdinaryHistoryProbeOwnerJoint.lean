import Uniform2754OrdinaryHistoryProbeOwnerCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


omit [DecidableEq D] [DecidableEq F] in
theorem joint (U : Finset D) (E F W : Type) [Fintype E] [Fintype F] [Fintype W]
    [DecidableEq E] [DecidableEq W] (r : ℕ) {w : N → ℚ} {z : N → ℕ}
    {cs : List Block} (h : Partition w z univ cs) (bill : ℕ → ℚ) :
    let m := Fintype.card D + (Fintype.card E - r)
    (∑ x ∈ rows U E F N W r,(∏ i ∈ support x,w i)*bill (∑ i ∈ support x,z i)) =
      ((U.card.choose r * (Fintype.card E).descFactorial r *
        m.factorial * (Fintype.card W).descFactorial (Fintype.card F) : ℕ) : ℚ) *
        aggregate cs (fun n k => if n=m then bill k else 0) := by
  intro m
  rw [weighted U E F W r (fun V : Finset N => (∏ i ∈ V,w i)*bill (∑ i ∈ V,z i)),
    ←tally h,payout]
  have e : powersetCard m (univ : Finset N) = univ.powerset.filter (fun x => x.card=m) := by
    ext x
    rw [mem_filter,mem_powerset,mem_powersetCard]
  rw [e,sum_filter]
  simp only [mul_ite,mul_zero,m]

#print axioms joint
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
