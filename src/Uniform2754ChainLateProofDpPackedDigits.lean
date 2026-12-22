import Mathlib.Tactic.Ring

/-! Carry-free evaluation of small polynomials at a power of two. -/
namespace Uniform2754.ProfileFit.Packed

def radix : ℕ := 2^96

theorem pos : 0 < radix := by decide

def digit (x d : ℕ) := x / radix^d % radix

theorem head_digit (x : ℕ) : digit x 0 = x % radix := by simp [digit]

theorem tail_digit (x d : ℕ) : digit x (d+1) = digit (x/radix) d := by
  rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ', mul_comm radix]

theorem lin (x y r : ℕ) (small : ∀ i, digit x i + r * digit y i < radix) (d : ℕ) :
    digit (x + r*y) d = digit x d + r * digit y d := by
  induction d generalizing x y with
  | zero =>
    have h := small 0
    simp only [head_digit] at h ⊢
    rw [Nat.add_mod, ← Nat.mul_mod_mod r y radix, Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  | succ d ih =>
    have h := small 0
    simp only [head_digit] at h
    have div : (x+r*y)/radix = x/radix + r*(y/radix) := by
      have eq : x+r*y = x%radix + r*(y%radix) + radix*(x/radix + r*(y/radix)) := by
        calc
          _ = (x%radix + radix*(x/radix)) + r*(y%radix + radix*(y/radix)) := by
            rw [Nat.mod_add_div, Nat.mod_add_div]
          _ = _ := by ring
      rw [eq, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt h, zero_add]
    rw [tail_digit, div, ih _ _ (fun i => by rw [←tail_digit, ←tail_digit]; exact small (i+1)),
      ←tail_digit, ←tail_digit]

theorem shifted (x d : ℕ) : digit (x*radix) (d+1) = digit x d := by
  rw [tail_digit, Nat.mul_div_cancel _ pos]

theorem first (x : ℕ) : digit (x*radix) 0 = 0 := by simp [head_digit]

#print axioms lin
end Uniform2754.ProfileFit.Packed
