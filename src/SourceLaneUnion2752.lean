import SourceLaneKernel2752
import SourceShiftCertificate2752

/-! SourceLean2752.md, One recent-count argument in the factored callback. -/
namespace RetainPacked2752.LaneFold
open Finset Products Content Pool
open RetainBatch2752 (value)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable (q : Nat) (ledger : List (List Nat)) (T : Tables)

def shortLanes : Cells := fun d w s m r =>
  let b := q-w.k
  if q ≤ 28 ∧ w.x ≤ b ∧ s+b ≤ q then
    add (fun i => add (fun j => pay (cold q d w i j)
      (applyState (fun z => kernel q ledger T d m r b s z i j) (profile w)))
        (b-w.x-i+1)) (min 25 (b-w.x)+1)
  else lanePrice q (factored q ledger T) d w s m r

theorem shortLanes_eq : shortLanes q ledger T = lanePrice q (factored q ledger T) := by
  funext d w s m r
  unfold shortLanes
  dsimp only
  split
  next h =>
    rw [triangle _ _ _ _ _ _ _ h.1 h.2.1]
    simp only [asSum, pay_mul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [kernel_eq _ _ _ _ _ _ _ _ _ _ _ h.2.2 h.2.1
      (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))]
  next => rfl

def laneUnion (w : Fin 3 → Nat) (s : Fin 3 → Config) :=
  let F := lastPrice 16 q (shortLanes q ledger T)
  value (priceAt (unseen (F true))) (unionThree w (fun i => incomingSeven (s i))) +
    value (priceAt (F false)) (unionThree w (fun i => runShift (s i) 7))

theorem laneUnion_eq (w : Fin 3 → Nat) (s : Fin 3 → Config) :
    laneUnion q ledger T w s = shiftUnion q ledger T w s := by
  simp only [laneUnion, shortLanes_eq, shiftUnion, tailPrice]

#print axioms shortLanes_eq
#print axioms laneUnion_eq
end RetainPacked2752.LaneFold
