import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Marginalize unobserved positions of the daily paired-run scan.
An injective family of labeled walks is bounded by the transition
product even if some walks are excluded. -/
namespace Uniform2754.EarlyReplay.Scan
open Finset
open scoped Classical
noncomputable section

abbrev State := Fin 3
abbrev Matrix := State → State → ℝ

variable {X ι : Type} (K : X → Matrix)

def product : List X → Matrix
  | [] => fun a b => if a = b then 1 else 0
  | x::xs => fun a b => ∑ j : State, K x a j * product xs j b

def weight (u : X → State) : List X → Matrix
  | [] => fun a b => if a = b then 1 else 0
  | x::xs => fun a b => K x a (u x) * weight u xs (u x) b

theorem append (xs ys : List X) (a b : State) :
    product K (xs ++ ys) a b =
      ∑ j : State, product K xs a j * product K ys j b := by
  induction xs generalizing a with
  | nil => simp [product]
  | cons x xs ih =>
    rw [List.cons_append,product]
    simp only [ih,mul_sum,product,sum_mul,mul_assoc]
    rw [sum_comm]

theorem product_nn (hn : ∀ x i j, 0 ≤ K x i j) (xs : List X) (a b : State) :
    0 ≤ product K xs a b := by
  induction xs generalizing a with
  | nil => simp [product]; split <;> norm_num
  | cons x xs ih =>
    rw [product]
    exact sum_nonneg fun j _ => mul_nonneg (hn _ _ _) (ih _)

theorem weight_le (hn : ∀ x i j, 0 ≤ K x i j) (xs : List X) (I : Finset ι)
    (u : ι → X → State)
    (hi : ∀ i ∈ I, ∀ j ∈ I, (∀ x ∈ xs, u i x = u j x) → i = j)
    (a b : State) :
    (∑ i ∈ I, weight K (u i) xs a b) ≤ product K xs a b := by
  induction xs generalizing I a with
  | nil =>
    rcases I.eq_empty_or_nonempty with h | ⟨i,hi'⟩
    · rw [h,sum_empty]
      exact product_nn K hn _ _ _
    have h : I = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (hi j hj i hi' (by simp)),
        fun hj => (mem_singleton.mp hj).symm ▸ hi'⟩
    rw [h, sum_singleton]
    exact le_rfl
  | cons x xs ih =>
    rw [product, ← sum_fiberwise (s:=I) (g:=fun i => u i x)]
    apply sum_le_sum
    intro j _
    let T := I.filter fun i => u i x = j
    have ht : ∀ i ∈ T, ∀ k ∈ T, (∀ y ∈ xs, u i y = u k y) → i = k := by
      intro i hi' k hk he
      apply hi i (mem_filter.mp hi').1 k (mem_filter.mp hk).1
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (mem_filter.mp hi').2.trans (mem_filter.mp hk).2.symm
      · exact he y hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih T ht j) (hn _ _ _))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun i h => ?_)
    rw [weight, (mem_filter.mp h).2]

theorem compress (blocks : List (List X)) :
    product K blocks.flatten = product (product K) blocks := by
  induction blocks with
  | nil => rfl
  | cons xs blocks ih =>
    funext a b
    rw [List.flatten_cons, append, ih, product]

#print axioms weight_le
#print axioms compress
end
end Uniform2754.EarlyReplay.Scan
