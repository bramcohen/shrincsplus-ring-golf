import Uniform2754OrdinaryHistoryProbeCenterIID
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

variable {B X : Type} [Fintype X] [DecidableEq B] [DecidableEq X]
    (hit : X → Finset B) (d : X)
theorem adjustAvoid (dark : hit d=∅) (v : X → ℚ) (a : ℚ × ℚ) (U : Finset B) :
    Signed.avoid hit (Signed.adjust d v a) U =
      a.1 + a.2 * Signed.avoid hit v U := by
  let R := univ.filter (fun x => ∀ b ∈ U,b ∉ hit x)
  have h : d ∈ R := by simp [R,dark]
  simp only [Signed.avoid,←sum_filter]
  simp only [Signed.adjust,sum_add_distrib,←mul_sum]
  rw [sum_ite_eq']
  exact congrArg (fun m => m + a.2 * ∑ x ∈ R,v x) (if_pos h)

theorem powerDiff (dark : hit d=∅) (v : X → ℚ) (S : Finset B) (n : ℕ) :
    diff (fun i => Signed.eval hit (List.replicate i v) S) n =
    ∑ U ∈ S.powerset,(-1:ℚ)^U.card * (-2036+2048*Signed.avoid hit v U)^n := by
  have h := Signed.collect hit d dark v (List.replicate n (-2036,2048)) S
  rw [List.map_replicate,Signed.iid] at h
  simp only [adjustAvoid hit d dark] at h
  exact h.symm
#print axioms powerDiff
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
