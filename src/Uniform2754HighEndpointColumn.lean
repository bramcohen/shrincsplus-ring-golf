import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Read the coefficients of a polynomial evaluated at a large natural base.
The weight bounds all discarded low digits together, even before checking
whether the base was large enough. -/
namespace Uniform2754.EndColumn
open Finset
variable {B d x y c e w v : ℕ}

def Column (B d x c w : ℕ) : Prop :=
  ∃ lo hi : ℕ, x = lo + c * B^d + hi * B^(d+1) ∧ lo * B ≤ w * B^d ∧ c ≤ w

theorem Column.add (a : Column B d x c w) (b : Column B d y e v) :
    Column B d (x+y) (c+e) (w+v) := by
  obtain ⟨l,h,rfl,h₁,h₂⟩ := a
  obtain ⟨m,i,rfl,h₃,h₄⟩ := b
  exact ⟨l+m,h+i,by ring,by rw [add_mul,add_mul]; exact Nat.add_le_add h₁ h₃,
    Nat.add_le_add h₂ h₄⟩

theorem Column.scale (a : Column B d x c w) (r : ℕ) :
    Column B d (r*x) (r*c) (r*w) := by
  obtain ⟨l,h,rfl,h₁,h₂⟩ := a
  exact ⟨r*l,r*h,by ring,by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left _ h₁,
    Nat.mul_le_mul_left _ h₂⟩

theorem Column.shift (a : Column B d x c w) :
    Column B (d+1) (B*x) c w := by
  obtain ⟨l,h,rfl,h₁,h₂⟩ := a
  refine ⟨B*l,h,by ring,?_,h₂⟩
  rw [mul_comm B l, pow_succ, ←mul_assoc]
  exact Nat.mul_le_mul_right _ h₁

theorem Column.first (B x w : ℕ) : Column B 0 (B*x) 0 w :=
  ⟨0,x,by ring,by simp,by simp⟩

theorem Column.one (B d : ℕ) : Column B d 1 (if d = 0 then 1 else 0) 1 := by
  cases d with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ d =>
    refine ⟨1,0,by simp,?_,by simp⟩
    simp only [one_mul]
    exact Nat.le_self_pow (by omega) B

theorem Column.sum {α : Type*} (s : Finset α) (f g h : α → ℕ)
    (a : ∀ i ∈ s, Column B d (f i) (g i) (h i)) :
    Column B d (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (a i (by simp)).add (ih fun j hj => a j (by simp [hj]))

theorem Column.read (a : Column B d x c w) (small : w < B) : x / B^d % B = c := by
  obtain ⟨l,h,rfl,h₁,h₂⟩ := a
  have pos : 0 < B^d := Nat.pow_pos (by omega)
  have lt : l < B^d := by
    by_contra! bad
    have r := (Nat.mul_lt_mul_of_pos_right small pos).trans_le
      (show B * B^d ≤ l * B by rw [mul_comm B]; exact Nat.mul_le_mul_right _ bad)
    exact (Nat.not_lt_of_ge h₁) r
  rw [pow_succ,show l + c * B^d + h * (B^d * B) = l + B^d * (c + B*h) by ring,
    Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : c < B)]

#print axioms Column.read
end Uniform2754.EndColumn
