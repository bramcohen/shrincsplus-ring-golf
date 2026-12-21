import Uniform2754IncompleteD1TurnFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n : ℕ} {F G : Fin n → ℕ} {p : Option (WaitingPair n)} {c : Choice n}
variable {i : Fin n}

theorem waitingOff (F : Fin n → ℕ) (z : TurnCase n) (reb : Bool) (off : i ∉ pairSet p) :
    waitingFees F p z reb i = F i := by
  cases p with
  | none => rfl
  | some w =>
    simp only [pairSet,mem_insert,mem_singleton,not_or] at off
    simp only [waitingFees,replaceFee,if_neg off.1,if_neg off.2]

theorem choiceOff (F : Fin n → ℕ) (disc : Bool) (off : i ∉ affected c) :
    choiceFees F disc c i = F i := by
  cases c with
  | idle => rfl
  | single l v f =>
    simp only [affected,mem_singleton] at off
    simp only [choiceFees,replaceFee,if_neg off]
  | pair l o =>
    simp only [affected,mem_insert,mem_singleton,not_or] at off
    simp only [choiceFees,replaceFee,if_neg off.1,if_neg off.2]

theorem spentSame (eq : ∀ i ∈ affected c, F i = G i) : spent F c = spent G c := by
  cases c with
  | idle => rfl
  | single l v f => rw [spent,spent,eq l (by simp [affected])]
  | pair l o => rw [spent,spent,eq l (by simp [affected]),eq o (by simp [affected])]

theorem choiceBalance (F : Fin n → ℕ) (r : Row) (t : ℕ) (s : State)
    (ne : ∀ l o, c = .pair l o → l ≠ o) :
    fees (choiceFees F (rebate r t s && !s.pending) c) * spent F c =
      fees F * released r t s c := by
  cases c with
  | idle => rfl
  | single l v f =>
    rw [choiceFees,spent,replaceFees,released]
    simp only [singleFee,releasePrice]
    split <;> norm_num
  | pair l o =>
    rw [choiceFees,spent,replaceTwo F (ne l o rfl)]
    simp [released]

#print axioms choiceBalance
#print axioms waitingOff
#print axioms choiceOff
#print axioms spentSame
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
