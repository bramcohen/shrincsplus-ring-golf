import Uniform2754IncompleteD1WaitingSet
import Uniform2754IncompleteD1BranchCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket} {y : Fin n → Ticket}
variable {tr : Trace n j} {z : TurnCase n}

theorem queuedAt (x : Ticket) (tr : Trace n j) (t : ℕ) :
    (waitingAt x tr t).isSome = queued tr t := by
  cases t with
  | zero => rfl
  | succ t =>
    cases h : atTime tr t with
    | none => simp [waitingAt,queued,paired,h]
    | some a => cases a <;> simp [waitingAt,queued,paired,h]

def turnMarks (e : Frame.Exposure k t u) (z : TurnCase n) :=
  Prefix.partitionMarks e.mask (z.kept ∩ e.marked.toFinset) e.marked

theorem turnCount (e : Frame.Exposure k t u) (z : TurnCase n) :
    z.kept.card = (z.kept \ e.marked.toFinset).card + (turnMarks e z).active.length := by
  rw [turnMarks,marked_length _ _ _ e.distinct]
  have eq : e.marked.toFinset ∩ (z.kept ∩ e.marked.toFinset) =
      z.kept ∩ e.marked.toFinset := inter_eq_right.mpr inter_subset_right
  rw [eq,card_sdiff_add_card_inter]

theorem turnFacts (e : Frame.Exposure k t u)
    (act : e.activeSet = active k x y tr t) (wait : e.waiting = waitingAt x tr t)
    (caseEq : realized e.activeSet e.waiting x y t = z) :
    let r := rowFor k n j
    let s := u.state.reset r t
    s.pending = queued tr t ∧ z.kept = survivors k x y tr t ∧
    z.mode e.waiting = modeOf x y tr t ∧
    e.activeSet ∪ pairSet e.waiting = busy k x y tr t ∧
    splitAt e.mask (survivors k x y tr t) e.marked u.state.marks =
      {turnMarks e z with retired := (turnMarks e z).retired ++ s.marks.retired} := by
  intro r s
  have kept : z.kept = survivors k x y tr t := by
    rw [←caseEq,act]
    exact realized_kept _
  refine ⟨e.status.trans (by rw [wait,queuedAt]),kept,?_,?_,?_⟩
  · rw [←caseEq,wait]
    exact waitingMode x y tr t _
  · rw [act,wait,waitingSet]
    rfl
  have marks : s.marks = u.state.marks := by
    unfold s State.reset
    split <;> rfl
  rw [marks,←kept]
  rfl

#print axioms turnFacts
#print axioms turnCount
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
