import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide

def digit (w i z : Nat) := (z / 2^(i*w)) % 2^w

def Below (w B z : Nat) := ∀ i, digit w i z < B

variable {w i k x y z B : Nat}

@[simp] theorem digitZero (w i : Nat) : digit w i 0 = 0 := by simp [digit]

theorem digitNext (w i z : Nat) : digit w (i+1) z = digit w i (z / 2^w) := by
  rw [digit,digit,Nat.div_div_eq_div_mul,Nat.succ_mul,Nat.add_comm (i*w),Nat.pow_add]

theorem digitAdd (i : Nat) (h : ∀ k, digit w k x + digit w k y < 2^w) :
    digit w i (x+y) = digit w i x + digit w i y := by
  have lo := h 0
  simp only [digit,Nat.zero_mul,Nat.pow_zero,Nat.div_one] at lo
  induction i generalizing x y with
  | zero =>
    simp only [digit,Nat.zero_mul,Nat.pow_zero,Nat.div_one]
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt lo)
  | succ i ih =>
    rw [digitNext,digitNext,digitNext,Nat.add_div (Nat.pow_pos (by decide : 0 < 2)),
      if_neg (Nat.not_le.mpr lo),Nat.add_zero]
    have hl (k : Nat) := h (k+1)
    simp only [digitNext] at hl
    apply ih
    · exact hl
    simpa [digit] using hl 0

theorem shiftDigit (w i k z : Nat) :
    digit w i (z <<< (k*w)) = if k ≤ i then digit w (i-k) z else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have e : z <<< ((k+1)*w) = (z <<< (k*w))*2^w := by
      rw [Nat.succ_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]
    rw [e]
    cases i with
    | zero => simp [digit,Nat.mul_mod_left]
    | succ i =>
      rw [digitNext,Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)),ih]
      simp

theorem Below.shift (h : Below w B z) (pos : 0 < B) (k : Nat) :
    Below w B (z <<< (k*w)) := by
  intro i
  rw [shiftDigit]
  split
  · exact h _
  exact pos

#print axioms digitAdd
#print axioms shiftDigit
end Uniform2754.SideEval.Wide
