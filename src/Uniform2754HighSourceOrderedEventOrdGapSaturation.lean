import Uniform2754HighSourceOrderedEventOrdGapKernel
import Mathlib.Tactic.Positivity

/-! Cap the number of arrivals on either output at two, charging
a fixed factor for each additional arrival. Every input must send
to the left, the right or both. -/
namespace Uniform2754.GapTransfer.Saturation
noncomputable section

inductive Count where
  | zero
  | one
  | two

open Count

def nextCount : Count → Count
  | zero => one
  | _ => two

def extra (x : ℝ) : Count → ℝ
  | two => x
  | _ => 1

abbrev Test := Count → Count → ℝ

def step (x y : ℝ) (f : Test) : Test := fun a b =>
  extra x a * f (nextCount a) b +
  extra y b * f a (nextCount b) +
  extra x a * extra y b * f (nextCount a) (nextCount b)

def sends (x y : ℝ) : ℕ → Test → ℝ
  | 0, f => f zero zero
  | n+1, f => sends x y n (step x y f)

def factor (x y : ℝ) := 6 + 3*x + 3*y + x*y

variable {x y : ℝ}

theorem step_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y)
    {f : Test} (hf : ∀ a b, 0 ≤ f a b) (a b : Count) :
    0 ≤ step x y f a b := by
  have hl : 0 ≤ extra x a := by cases a <;> simp [extra,hx]
  have hr : 0 ≤ extra y b := by cases b <;> simp [extra,hy]
  unfold step
  exact add_nonneg (add_nonneg (mul_nonneg hl (hf _ _)) (mul_nonneg hr (hf _ _)))
    (mul_nonneg (mul_nonneg hl hr) (hf _ _))

theorem three (hx : 0 ≤ x) (hy : 0 ≤ y)
    {f : Test} (hf : ∀ a b, 0 ≤ f a b) :
    sends x y 3 f ≤ factor x y * sends x y 2 f := by
  have h20 := hf two zero
  have h02 := hf zero two
  have h11 := hf one one
  have h21 := hf two one
  have h12 := hf one two
  rw [← sub_nonneg]
  simp only [factor,sends,step,extra,nextCount]
  ring_nf
  positivity

theorem cap (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ)
    {f : Test} (hf : ∀ a b, 0 ≤ f a b) :
    sends x y (n+2) f ≤ factor x y ^ n * sends x y 2 f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    change sends x y (n+2) (step x y f) ≤ _
    refine (ih (step_nonneg hx hy hf)).trans ?_
    have h : 0 ≤ factor x y := by unfold factor; positivity
    exact (mul_le_mul_of_nonneg_left (three hx hy hf) (pow_nonneg h n)).trans_eq
      (by rw [pow_succ, mul_assoc])

#print axioms cap
end
end Uniform2754.GapTransfer.Saturation
