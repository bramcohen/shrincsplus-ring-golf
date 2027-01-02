import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

def digit (B x i : ℕ) := x / B^i % B

structure Mix where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Mix
variable (m : Mix)

def combine (x y z : ℕ) := m.a*x + m.b*y + m.c*z

theorem split (B x y z : ℕ) :
    m.combine x y z = m.combine (x%B) (y%B) (z%B) +
      B * m.combine (x/B) (y/B) (z/B) := by
  unfold combine
  calc
    _ = m.a*(x%B+B*(x/B)) + m.b*(y%B+B*(y/B)) + m.c*(z%B+B*(z/B)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by ring

theorem combine_digit {B : ℕ} (pos : 0 < B) (x y z : ℕ)
    (small : ∀ i, m.combine (digit B x i) (digit B y i) (digit B z i) < B) (i : ℕ) :
    digit B (m.combine x y z) i =
      m.combine (digit B x i) (digit B y i) (digit B z i) := by
  unfold digit at small
  have q (n : ℕ) : m.combine x y z / B^n = m.combine (x/B^n) (y/B^n) (z/B^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ,← Nat.div_div_eq_div_mul]
      rw [ih,m.split B,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (small n),zero_add]
  unfold digit
  rw [q,m.split B,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small i)]

end Mix

theorem digit_shift {B : ℕ} (pos : 0 < B) (x k i : ℕ) :
    digit B (B^k * x) i = if k ≤ i then digit B x (i-k) else 0 := by
  unfold digit
  split
  · next h =>
    rw [show B^i = B^k * B^(i-k) by rw [← pow_add,Nat.add_sub_of_le h],
      Nat.mul_div_mul_left _ _ (Nat.pow_pos pos)]
  · next h =>
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
    rw [e,pow_add,pow_succ,mul_assoc,mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos pos),
      Nat.mul_mod_right]

def Bounded (B x u : ℕ) := ∀ i, digit B x i ≤ u

theorem bounded_shift {B x u : ℕ} (pos : 0 < B) (h : Bounded B x u) (k : ℕ) :
    Bounded B (B^k*x) u := by
  intro i
  rw [digit_shift pos]
  split
  · exact h _
  · exact Nat.zero_le _

#print axioms Mix.split
#print axioms Mix.combine_digit
#print axioms digit_shift
#print axioms bounded_shift
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
