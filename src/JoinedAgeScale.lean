import Uniform2754LightCost

/-! Scale continuation fees after a complete age step. -/
namespace JoinedAge
open Uniform2754.LightCost

theorem liftSum {f g : Nat → Nat} {a b n : Nat}
    (h : ∀ j < n, f j * a ≤ g j * b) : sumTo f n * a ≤ sumTo g n * b := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, sumTo, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self _))

theorem liftCost (D R q k x n : Nat) (M : Nat → Nat)
    (W : Nat → Nat → Nat → Nat → Nat → Nat) (F G : Nat → Nat → Nat → Nat)
    (a b : Nat)
    (h : k+x+n ≤ q → ∀ s ≤ k+n, ∀ bit < 2, ∀ tag < 4, (s = k+n → tag = 0) →
      F bit s tag * a ≤ G bit s tag * b) :
    costN D R q k x n M W F * a ≤ costN D R q k x n M W G * b := by
  unfold costN
  split
  · rename_i ok
    rw [Nat.mul_assoc _ _ a, Nat.mul_assoc _ _ b]
    apply Nat.mul_le_mul_left
    refine liftSum fun s hs => liftSum fun bit hi => liftSum fun t ht => ?_
    rw [Nat.mul_assoc _ _ a, Nat.mul_assoc _ _ b]
    apply Nat.mul_le_mul_left
    apply h ok s (Nat.le_of_lt_succ hs) bit hi
    · split <;> omega
    · intro he
      simp [he]
  · simp

/-- Pay the scaled row from a single upward-rounded bound for all arrival counts. -/
theorem liftRow {raw priced : Nat → Nat} {n unit scale divisor proposal : Nat}
    (step : ∀ i < n, raw i * unit ≤ priced i * scale)
    (check : sumTo priced n ≤ divisor * proposal) :
    sumTo raw n * unit ≤ divisor * scale * proposal := by
  refine Nat.le_trans (liftSum step) ?_
  rw [Nat.mul_assoc, Nat.mul_comm scale, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ check

/-- Ceiling division used once per complete row, including the terminal. -/
def up (x divisor : Nat) := (x + divisor - 1) / divisor

theorem up_bound (x divisor : Nat) (pos : 0 < divisor) :
    x ≤ divisor * up x divisor := by
  unfold up
  have eq := Nat.mod_add_div (x + divisor - 1) divisor
  have rem := Nat.mod_lt (x + divisor - 1) pos
  omega

theorem up_terminal (raw unit divisor : Nat) (pos : 0 < divisor) :
    raw * unit ≤ up (raw * unit) divisor * divisor := by
  rw [Nat.mul_comm _ divisor]
  exact up_bound _ _ pos

theorem up_row {raw priced : Nat → Nat} {n unit scale divisor : Nat}
    (step : ∀ i < n, raw i * unit ≤ priced i * scale) (pos : 0 < divisor) :
    sumTo raw n * unit ≤ up (sumTo priced n) divisor * (divisor * scale) := by
  rw [Nat.mul_comm _ (divisor * scale)]
  exact liftRow step (up_bound _ _ pos)

#print axioms liftCost
#print axioms liftRow
#print axioms up_terminal
#print axioms up_row
end JoinedAge
