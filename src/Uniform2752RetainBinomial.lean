import Uniform2752RetainChoices
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Positivity

namespace Uniform2752.Retain
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem pascal (n : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range (n+1+1), ((n+1).choose i : ℚ) * f i) =
    (∑ i ∈ range (n+1), (n.choose i : ℚ) * f (i+1)) +
    (∑ i ∈ range (n+1), (n.choose i : ℚ) * f i) := by
  rw [sum_range_succ', sum_range_succ' (fun i => (n.choose i : ℚ) * f i)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ,
    Nat.cast_add, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun i => (n.choose (i+1) : ℚ) * f (i+1))]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul,
    add_zero, add_assoc]

theorem distribute_eq (n : ℕ) (f : ℕ → ℕ → ℚ) :
    distribute n f = ∑ i ∈ range (n+1), (n.choose i : ℚ) * f i (n-i) := by
  induction n generalizing f with
  | zero => simp [distribute]
  | succ n ih =>
    rw [distribute, ih, ih, pascal n (fun i => f i (n+1-i))]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      rw [Nat.succ_sub_succ_eq_sub]
    apply sum_congr rfl
    intro i hi
    rw [show n+1-i=n-i+1 by rw [mem_range] at hi; omega]

theorem pick_congr (xs : List ℕ) {f g : List ℕ → ℕ → ℚ}
    (h : ∀ ys i, ys.length+i=xs.length → f ys i = g ys i) : pick xs f = pick xs g := by
  induction xs generalizing f g with
  | nil => exact h [] 0 rfl
  | cons u xs ih =>
    rw [pick, pick]
    refine congrArg₂ (· + ·) (ih ?_) (congrArg (fun x : ℚ => (u : ℚ)*x) (ih ?_))
    · intro ys i eq
      exact h (u :: ys) i (by simp only [List.length_cons]; omega)
    intro ys i eq
    exact h ys (i+1) (by simp only [List.length_cons]; omega)

theorem pick_append (xs ys : List ℕ) (f : List ℕ → ℕ → ℚ) :
    pick (xs ++ ys) f =
    pick xs (fun x i => pick ys (fun y j => f (x ++ y) (i+j))) := by
  induction xs generalizing f with
  | nil => simp [pick]
  | cons u xs ih =>
    simp only [List.cons_append, pick, ih, Nat.succ_add, Nat.add_succ]

theorem pick_replicate (n u : ℕ) (f : List ℕ → ℕ → ℚ) :
    pick (List.replicate n u) f =
    ∑ i ∈ range (n+1), (n.choose i : ℚ) * (u : ℚ)^i * f (List.replicate (n-i) u) i := by
  induction n generalizing f with
  | zero => simp [pick]
  | succ n ih =>
    rw [List.replicate_succ, pick, ih, ih, mul_sum, add_comm]
    simp only [mul_assoc]
    rw [pascal n (fun i => (u : ℚ)^i * f (List.replicate (n+1-i) u) i)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i _
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    apply sum_congr rfl
    intro i hi
    rw [show n+1-i=n-i+1 by rw [mem_range] at hi; omega, List.replicate_succ]

theorem pick_sum {α : Type} (xs : List ℕ) (s : Finset α) (f : α → List ℕ → ℕ → ℚ) :
    pick xs (fun ys i => ∑ a ∈ s, f a ys i) = ∑ a ∈ s, pick xs (f a) := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [pick]
    rw [ih (fun a ys i => f a (u :: ys) i), ih (fun a ys i => f a ys (i+1))]
    rw [sum_add_distrib, mul_sum]

def mass (xs : List ℕ) (r : ℕ) := pick xs (fun _ i => if i=r then 1 else 0)

theorem pick_total (xs : List ℕ) (f : ℕ → ℚ) :
    pick xs (fun _ i => f i) = ∑ i ∈ range (xs.length+1), mass xs i * f i := by
  let F (r : ℕ) (_ : List ℕ) (i : ℕ) : ℚ := f r * (if i=r then 1 else 0)
  calc
    _ = pick xs (fun ys i => ∑ r ∈ range (xs.length+1), F r ys i) := by
      apply pick_congr
      intro ys i h
      have hi : i ∈ range (xs.length+1) := by rw [mem_range]; omega
      simp [F, hi, mul_ite]
    _ = _ := by
      rw [pick_sum]
      apply sum_congr rfl
      intro r _
      unfold F mass
      rw [pick_mul, mul_comm]

/-- The two splits are binomial once the marked subsets have been chosen. -/
theorem three_eq (xs ys : List ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) :
    pick xs (fun x n => pick ys (fun y u => pick x (fun z i =>
      pick y (fun _ v => pick z (fun _ j => f n (i+u) (j+v) (u+v)))))) =
    ∑ r ∈ range (xs.length+1), mass xs r *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (ys.length+1), mass ys a *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) * f n b (r-n+a-b) a := by
  rw [three]
  simp_rw [distribute_eq, pick_total]

end Uniform2752.Retain
