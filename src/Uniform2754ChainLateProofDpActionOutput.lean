import Uniform2754ChainLateProofDpRoutePending
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem action_output {d : Fin j} {act : Action n} {S J : Finset (Fin n)} {m : ℕ}
    (coarse : Bool) (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val (stateAt coarse k x y a d.val).pending m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    act.output j d.val (stateAt coarse k x y a d.val) S.card m
      (act.newCount (counted k x y a (lowerDate j d.val) d.val)) =
      outputAt coarse k x y a d.val := by
  have lo : lowerDate j d.val ≤ d.val := by unfold lowerDate; split <;> omega
  have pe : (stateAt coarse k x y a d.val).pending = true ↔ (pending a d.val).Nonempty := by
    change decide (1 < (restart k x y a d.val).card) = true ↔ _
    rw [decide_eq_true_eq,pending_size plan]
  have count : resetCount j d.val (stateAt coarse k x y a d.val) =
      (counted k x y a (lowerDate j d.val) d.val).card :=
    register_count coarse d.val _ _ _ plan
  have flags : stepFlags (startDate j) (CensusDp.base j) d.val
      (stateAt coarse k x y a d.val).live (stateAt coarse k x y a d.val).flags
      (act.hasExtra (stateAt coarse k x y a d.val).pending) act.active =
      (stateAt coarse k x y a (d.val+1)).flags := action_flags plan h pe
  unfold Action.output out outputAt
  dsimp only
  rw [←resolved_size plan h res survive,action_pending plan h,count,←output_count plan h lo,
    state_count,flags,resolved_code plan h res survive]
  rfl

#print axioms action_output
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
