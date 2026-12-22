import Uniform2754IncompleteSideDigits
namespace Uniform2754.SideEval.Wide

variable {w x y a b : Nat}

theorem scaleLane (small : ∀ i, a * digit w i x < 2^w) (j : Nat) :
    digit w j (a*x) = a * digit w j x := by
  induction a generalizing j with
  | zero => simp
  | succ a ih =>
    simp only [Nat.succ_mul] at small
    have eq := ih (fun i => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (small i)) j
    have each (i : Nat) : digit w i (a*x) = a * digit w i x := by
      exact ih (fun k => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (small k)) i
    rw [Nat.succ_mul,digitAdd _ (by intro i; rw [each]; exact small _),eq,Nat.succ_mul]

theorem affineLane (small : ∀ i, digit w i x + a * digit w i y < 2^w) (j : Nat) :
    digit w j (x+a*y) = digit w j x + a * digit w j y := by
  have eq := scaleLane (a:=a) (w:=w) (x:=y)
    (fun i => Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (small i))
  rw [digitAdd _ (by intro i; rw [eq]; exact small _),eq]

def appendLane (w a x : Nat) := x + a * (x <<< (1*w))

theorem appendDigit (h : ∀ i, digit w i x ≤ b) (room : b + a*b < 2^w) (j : Nat) :
    digit w j (appendLane w a x) =
      digit w j x + a * (if 1 ≤ j then digit w (j-1) x else 0) := by
  unfold appendLane
  have s (i : Nat) : digit w i (x <<< (1*w)) ≤ b := by
    rw [shiftDigit]
    split
    · exact h _
    exact Nat.zero_le _
  rw [affineLane (y:=x <<< (1*w)) (fun i => Nat.lt_of_le_of_lt (Nat.add_le_add (h i) (Nat.mul_le_mul_left a (s i))) room),
    shiftDigit]

#print axioms appendDigit
end Uniform2754.SideEval.Wide
