import Uniform2754ChainRepairEngine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Credit
variable {r : Run} {t : Option Wide.Ticket} {c : Credit} {M : ℚ}
def clean (c : Credit) := ∀ b,0 ≤ c.fee b

theorem cleanFresh : clean fresh := by intro b;unfold fee;positivity

theorem pinLow (h : 0 ≤ M) (s : ℕ) (t : Wide.Ticket) (b : Bool) :
    0 ≤ markedFee s t M b := by
  unfold markedFee tenth;split <;> positivity

theorem doneLow (h : 0 ≤ M) (s : ℕ) (r : Run) : clean (done s r M) := by
  intro e
  unfold done
  split
  · exact div_nonneg h (by positivity)
  cases e
  · exact div_nonneg h (by positivity)
  exact div_nonneg (div_nonneg h (by positivity)) (by positivity)

theorem faceBound (h : c.clean) : 0 ≤ c.face ∧ c.face ≤ c.fee true := by
  cases c with
  | fresh | center => exact ⟨h true,le_rfl⟩
  | gone | pin => exact ⟨le_rfl,h true⟩

theorem cleanMove (h : c.clean) (s : ℕ) (r : Run) (t : Option Wide.Ticket) :
    clean (move s c r t) := by
  unfold move
  split
  · exact doneLow (faceBound h).1 _ _
  cases t with
  | none => exact h
  | some y => exact pinLow (h true) s y

def bill (s : ℕ) (r : Run) (t : Option Wide.Ticket) (used : Bool) :=
  (move s (center 1) r t).fee used

def debit (r : Run) (t : Option Wide.Ticket) (used : Bool) :=
  decide (r≠.dark) || t.isSome || used

theorem billNN (s : ℕ) (r : Run) (t : Option Wide.Ticket) (used : Bool) :
    0 ≤ bill s r t used :=
  cleanMove (c:=center 1) (fun _ => zero_le_one) s r t used

theorem doneScale (s : ℕ) (r : Run) (M : ℚ) (b : Bool) :
    (done s r M).fee b = M * (done s r 1).fee b := by
  unfold done
  split <;> cases b <;> simp only [fee,directMass,again,if_true,Bool.false_eq_true,if_false] <;> ring

theorem pinScale (s : ℕ) (t : Wide.Ticket) (M : ℚ) (b : Bool) :
    markedFee s t M b=M*markedFee s t 1 b := by
  unfold markedFee tenth;split <;> ring

theorem transfer (s : ℕ) (b : Bool) (h : c.clean) :
    (move s c r t).fee b ≤ c.fee (debit r t b) * bill s r t b := by
  by_cases d : r≠.dark
  · unfold bill debit move
    rw [if_pos d,if_pos d,decide_eq_true d,Bool.true_or,Bool.true_or,doneScale]
    exact mul_le_mul_of_nonneg_right (faceBound h).2 (doneLow zero_le_one _ _ _)
  have m := not_not.mp d
  subst r
  cases t with
  | none => change c.fee b ≤ c.fee b * 1;rw [mul_one]
  | some y => exact le_of_eq (pinScale s y (c.fee true) b)
#print axioms transfer
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

