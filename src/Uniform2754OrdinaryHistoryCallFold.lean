import Uniform2754OrdinaryHistoryPlan

/-! Shared draw, split and terminal accounting. See DrawCallManifest2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.CallFold
open Finset
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false

universe u v w

structure Output (α : Type u) where
  stop : α
  draw : Nat → α → α
  splitStop : Nat → Nat → α
  splitPush : Nat → Nat → α → α

def eval {α : Type u} (out : Output α) (support : Nat → Finset Nat)
    (lower : Nat → Nat) (rule : Nat → Nat → Move) :
    Nat → Nat → Nat → (α → ℚ) → ℚ
  | 0, _, _, g => g out.stop
  | n+1, h, k, g =>
    if k = 0 then g out.stop else
    match rule h k with
    | .stop => g out.stop
    | .draw =>
      ∑ v ∈ support h, ((min v k : Nat) : ℚ) / k *
        eval out support lower rule n h (k-v) (fun x => g (out.draw v x))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (if k ≤ m*h then g (out.splitStop m h) else
            eval out support lower rule n (lower h) (k-m*h) (fun x => g (out.splitPush m h x))) /
          m.factorial
      else g out.stop

theorem compare {α : Type u} {β : Type v} (a : Output α) (b : Output β)
    (support : Nat → Finset Nat) (lower : Nat → Nat) (rule : Nat → Nat → Move)
    (R : α → β → Prop)
    (stop : R a.stop b.stop)
    (draw : ∀ v {x y}, R x y → R (a.draw v x) (b.draw v y))
    (splitStop : ∀ m h, R (a.splitStop m h) (b.splitStop m h))
    (splitPush : ∀ m h {x y}, R x y → R (a.splitPush m h x) (b.splitPush m h y))
    (n h k : Nat) (f : α → ℚ) (g : β → ℚ) (le : ∀ x y, R x y → f x ≤ g y) :
    eval a support lower rule n h k f ≤ eval b support lower rule n h k g := by
  induction n generalizing h k f g with
  | zero => exact le _ _ stop
  | succ n ih =>
    simp only [eval]
    by_cases empty : k = 0
    · simp only [if_pos empty]
      exact le _ _ stop
    simp only [if_neg empty]
    cases rule h k with
    | stop => exact le _ _ stop
    | draw =>
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ih _ _ _ _ fun x y related => le _ _ (draw v related)
    | split c =>
      by_cases room : k ≤ c*h
      · simp only [if_pos room]
        refine sum_le_sum fun m _ => div_le_div_of_nonneg_right ?_ (by positivity)
        by_cases done : k ≤ m*h
        · simp only [if_pos done]
          exact le _ _ (splitStop m h)
        simp only [if_neg done]
        exact ih _ _ _ _ fun x y related => le _ _ (splitPush m h related)
      simp only [if_neg room]
      exact le _ _ stop

theorem linear {α : Type u} {Y : Type w} (out : Output α) (support : Nat → Finset Nat)
    (lower : Nat → Nat) (rule : Nat → Nat → Move)
    (n h k : Nat) (S : Finset Y) (g : Y → α → ℚ) :
    eval out support lower rule n h k (fun x => ∑ i ∈ S, g i x) =
      ∑ i ∈ S, eval out support lower rule n h k (g i) := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih =>
    simp only [eval]
    by_cases empty : k = 0
    · simp only [if_pos empty]
    simp only [if_neg empty]
    cases rule h k with
    | stop => rfl
    | draw =>
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← mul_sum]
      exact congrArg (_ * ·) (ih _ _ (fun i x => g i (out.draw v x)))
    | split c =>
      by_cases room : k ≤ c*h
      · simp only [if_pos room]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [← sum_div]
        by_cases done : k ≤ m*h
        · simp only [if_pos done]
        simp only [if_neg done]
        exact congrArg (· / (m.factorial : ℚ))
          (ih _ _ (fun i x => g i (out.splitPush m h x)))
      simp only [if_neg room]

#print axioms compare
#print axioms linear
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.CallFold
