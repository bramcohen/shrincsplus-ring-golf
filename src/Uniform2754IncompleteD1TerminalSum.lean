import Uniform2754IncompleteD1TerminalBill
import Uniform2754IncompleteD1ChargeWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (chargeWord chargeSlot chargeDigit)
open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem terminalHeight (s : State) : (terminalClass s).2 < 4 := by
  unfold terminalClass
  dsimp only
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact lt_of_le_of_lt (min_le_right _ _)
    (Nat.lt_succ_of_le (Nat.add_le_add (Nat.add_le_add (bit _) (bit _)) (bit _)))

def terminalAmount (r : Row) (s : ℕ → State) (m : ℕ → ℕ) (i : ℕ) :=
  if m i = 0 then 0 else m i * terminalUnits r (s i)

def terminalWord (r : Row) (n : ℕ) (s : ℕ → State) (m : ℕ → ℕ) :=
  chargeWord n (terminalAmount r s m) (fun i => terminalClass (s i))

theorem terminalSum {r : Row} {n w : ℕ} (source s : ℕ → State) (m : ℕ → ℕ)
    (reset : ∀ i < n, m i ≠ 0 → (source i).reset r r.last = s i)
    (size : ∀ i < n, m i ≠ 0 → (s i).marks.active.length ≤ (s i).center)
    (hi : ∀ i < n, m i ≠ 0 → (s i).center ≤ 28)
    (pos : 0 < w) (room : terminalWord r n s m 1 < 2^w)
    {z : ℕ × ℕ} (hz : z.2 < 4) :
    (∑ i ∈ range n, (m i : ℚ) * step rankPrice r r.last (payout z) (source i)) =
      (digit w (chargeSlot z) (terminalWord r n s m (2^w)) : ℚ) / 2^78 := by
  unfold terminalWord at room ⊢
  rw [chargeDigit pos room (fun i _ _ => terminalHeight (s i)) hz,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i h
  by_cases zero : m i = 0
  · simp [terminalAmount,zero]
  have lt := mem_range.mp h
  rw [terminalStep _ _ _ (reset i lt zero) (size i lt zero) (hi i lt zero),terminalAmount,
    if_neg zero]
  split
  · rw [mul_one,Nat.cast_mul,←mul_div_assoc]
  rw [mul_zero,mul_zero,Nat.cast_zero,zero_div]

#print axioms terminalSum
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
