import Uniform2754ChainLateProofDpRouteOutput
import Uniform2754ChainLateProofDpForming
import Uniform2754ChainLateProofDpWeightPair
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

theorem pending_extra (plan : admissibleStops k x y a r) {t : ℕ}
    (mem : (pending a t).Nonempty) :
    ∃ i ∈ restart k x y a t, 1 < rawFactor k x (y i) j (t+1) := by
  obtain ⟨i,hi⟩ := mem
  obtain ⟨d,rfl,q,p,_⟩ := pending_mem.mp hi
  let b := !(Event.turn x d.val)
  have test := plan.1 d
  rw [p,positiveAt] at test
  refine ⟨q b,(pairRestart plan d p).2 b |>.2,?_⟩
  rw [pendingFee j (test b).1 (test b).2]
  exact outer_extra _ _ _

variable {d : Fin j} {act : Action n} {pend : Bool}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (pe : pend = true ↔ (pending a d.val).Nonempty)
include plan h pe

theorem takes_extra :
    act.hasExtra pend = dayExtra k x y (encode k x y a) d.val := by
  have ex : dayExtra k x y (encode k x y a) d.val ↔
      ∃ i ∈ restart k x y a d.val, 1 < rawFactor k x (y i) j (d.val+1) :=
    extra_iff (encode k x y a) d.castSucc (fun i m => (mem_filter.mp m).2.2)
  apply Bool.eq_iff_iff.mpr
  rw [ex]
  cases pend
  · have empty := not_nonempty_iff_eq_empty.mp (fun m => Bool.false_ne_true (pe.mpr m))
    rw [takes_restart plan h,empty,union_empty]
    cases act with
    | idle => simp [Action.hasExtra,Action.newLanes]
    | duo q => simp [Action.hasExtra,Action.newLanes]
    | single i c u =>
      have test := plan.1 d
      rw [h.2.1,positiveAt] at test
      have fee := (direct_result j test.1 c h.2.2).2
      cases c <;> cases u <;> norm_num [Action.hasExtra,Action.newLanes,fee]
  · exact iff_of_true (by cases act <;> simp [Action.hasExtra]) (pending_extra plan (pe.mp rfl))

theorem takes_active :
    (restart k x y a d.val).card ≠ 0 ∨ (∃ q, a d = .inr q) ↔
      act.hasExtra pend ∨ act.active := by
  rw [takes_restart plan h]
  cases act with
  | idle =>
    simp only [Action.newLanes,empty_union,h.2,or_false,Action.hasExtra,Action.active,
      Bool.false_eq_true,←Nat.pos_iff_ne_zero,card_pos,pe]
  | single i c u =>
    exact iff_of_true (.inl (card_pos.mpr ⟨i,mem_union.mpr (.inl (mem_singleton_self _))⟩).ne')
      (.inr rfl)
  | duo q => exact iff_of_true (.inr ⟨q,h.2⟩) (.inr rfl)

#print axioms takes_extra
#print axioms takes_active
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
