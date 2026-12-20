import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset
set_option maxHeartbeats 900000

theorem mergePerm (d e h a : ℕ) (c : e≤d) (l : h≤e) (r : a≤d-e) :
    d.choose e * (e.descFactorial h * (d-e).descFactorial a) =
      d.descFactorial (h+a)*(d-(h+a)).choose (e-h) := by
  have y : e-h ≤ d-(h+a) := by omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos (e-h))
    (Nat.factorial_pos (d-e-a)))
  calc
    _ = d.choose e * ((e-h).factorial * e.descFactorial h) *
        ((d-e-a).factorial * (d-e).descFactorial a) := by ring
    _ = d.factorial := by rw [Nat.factorial_mul_descFactorial l, Nat.factorial_mul_descFactorial r,
      Nat.choose_mul_factorial_mul_factorial c]
    _ = ((d-(h+a)).choose (e-h) * (e-h).factorial * (d-(h+a)-(e-h)).factorial) *
        d.descFactorial (h+a) := by
      rw [Nat.choose_mul_factorial_mul_factorial y,Nat.factorial_mul_descFactorial (by omega)]
    _ = _ := by rw [show d-(h+a)-(e-h) = d-e-a by omega];ring

theorem mergePowers (d h a U V : ℕ) :
    (∑ e ∈ range (d+1), d.choose e * (e.descFactorial h * (d-e).descFactorial a) *
      U^(e-h) * V^(d-e-a)) = d.descFactorial (h+a)*(U+V)^(d-(h+a)) := by
  by_cases m : h+a≤d
  · rw [add_pow,mul_sum]
    symm
    refine sum_of_injOn (fun e => e+h) ?_ ?_ ?_ ?_
    · intro x _ y _ e; exact Nat.add_right_cancel e
    · intro e w; simp only [mem_coe,mem_range] at w ⊢;omega
    · intro e t x
      have ht := mem_range.mp t
      by_cases l : h≤e
      · have z : d-e<a := by
          by_contra! z
          apply x;exact ⟨e-h,by simp only [mem_coe,mem_range];omega,Nat.sub_add_cancel l⟩
        rw [Nat.descFactorial_of_lt z];simp
      rw [Nat.descFactorial_of_lt (not_le.mp l)];simp
    intro e p
    have g := mem_range.mp p
    rw [mergePerm d (e+h) h a (by omega) (by omega) (by omega),Nat.add_sub_cancel,
      show d-(e+h)-a=d-(h+a)-e by omega,Nat.cast_id];ring
  rw [Nat.descFactorial_of_lt (not_le.mp m),zero_mul]
  apply sum_eq_zero
  intro e _
  by_cases c : e<h
  · simp [Nat.descFactorial_of_lt c]
  by_cases l : d<e
  · simp [Nat.choose_eq_zero_of_lt l]
  simp [Nat.descFactorial_of_lt (show d-e<a by omega)]
#print axioms mergePowers
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
