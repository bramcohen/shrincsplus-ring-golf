import Uniform2754ChainLateProofDpRouteSets
import Uniform2754ChainLateProofDpValid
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

def Action.mask (C V : Finset (Fin n)) (serves : Bool) : Action n → Finset (Fin n)
  | .idle => if ¬serves ∧ C ⊆ V then smallGroup C else ∅
  | .single i _ hit => if hit then ∅ else {i}
  | .duo _ => ∅

theorem takes_mask {d : Fin j} {act : Action n} (h : takes k x y a d act)
    {serves : Bool} (service : serves = true ↔ grant k x a d.val) :
    act.mask (retained k x y a d.val) (retained k x y a (d.val+1)) serves =
      eligibility k x y a d.val := by
  rw [eligibility,dif_pos d.isLt]
  cases act with
  | idle =>
    obtain ⟨empty,none⟩ := h
    simp only [Action.mask,needCenter,service,empty,none,not_false_eq_true,true_and,
      filter_empty]
  | single i center hit =>
    obtain ⟨freshEq,m,_⟩ := h
    cases hit <;> simp [Action.mask,needCenter,freshEq,m]
    ext l
    simp [eq_comm]
  | duo q =>
    obtain ⟨empty,m⟩ := h
    simp [Action.mask,needCenter,empty,m]

theorem idle_code (C V : Finset (Fin n)) (s : Bool) :
    testCode C V (Action.idle.mask C V s) =
      if !s && (C ∩ V).card = C.card && 0 < C.card && C.card ≤ 3 then 2 else 3 := by
  have iff : (C ∩ V).card = C.card ↔ C ⊆ V := by
    rw [←inter_eq_left]
    exact ⟨fun e => eq_of_subset_of_card_le inter_subset_left e.ge, fun e => by rw [e]⟩
  simp only [Action.mask,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true,iff]
  cases s <;> by_cases sub : C ⊆ V <;>
    simp only [Bool.false_eq_true,not_false_eq_true,not_true_eq_false,true_and,false_and,
      sub,and_false,if_false,if_true,group_code,Bool.and_eq_true,decide_eq_true_eq] <;>
    simp [testCode]

#print axioms takes_mask
#print axioms idle_code
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
