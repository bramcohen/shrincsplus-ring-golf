import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def initialHistory (m : ℕ) : Hist := ⟨m,false,m,0,[],[],0⟩

theorem initial_state (plan : admissibleStops k x y a r) (coarse : Bool) :
    stateAt coarse k x y a 0 = initialHistory (initialSet k x y).card := by
  have small : ¬1 < (restart k x y a 0).card := by
    rw [pending_iff plan]
    simp
  have empty : pending a 0 = ∅ := by simp [pending,pendingAt]
  have eq : retained k x y a 0 = initialSet k x y := by
    simp [retained,reached,initialSet,selectedSet]
  obtain ⟨l,d⟩ := begin_masks (eligibility k x y a) 0 (retained k x y a 0)
  simp only [Nat.mul_zero] at l d
  simp only [stateAt,registers,Nat.zero_le,if_true,Nat.zero_div,l,d,atReset,empty,
    union_empty,small,decide_false,flagsAt,record,initialHistory]
  rw [eq]

#print axioms initial_state
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
