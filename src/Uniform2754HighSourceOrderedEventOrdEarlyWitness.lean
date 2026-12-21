import Uniform2754HighSourceOrderedEventOrdEarlyFlatten
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An injection into assignments suffices to use a positive
contraction certificate. The schedule may even repeat indices. -/
namespace Uniform2754.EarlyReplay.Expr
open Digit Table Finset
open scoped Classical
noncomputable section

def blank : Env := fun _ => low

def extensions (i : Nat) (t : Bool) (u : Env) : List Env :=
  [setAt u i low, setAt u i mid] ++ if t then [setAt u i high] else []

def assignments : Schedule → List Env
  | [] => [blank]
  | (i,t)::l => (assignments l).flatMap (extensions i t)

theorem extension_sum (i : Nat) (t : Bool) (f : Env → Nat) (xs : List Env) :
    ((xs.flatMap (extensions i t)).map f).sum = (xs.map (marginal i t f)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    cases t <;> simp [extensions, marginal, Nat.add_assoc]

theorem assignments_sum (f : Env → Nat) (l : Schedule) :
    ((assignments l).map f).sum = integrate l f blank := by
  induction l generalizing f with
  | nil => simp [assignments, integrate]
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    rw [assignments, extension_sum, integrate, ih]

def Fits (l : Schedule) (u : Env) : Prop :=
  (∀ i, (∀ t, (i,t) ∉ l) → u i = low) ∧
  (∀ i, (i,false) ∈ l → u i ≠ high)

theorem Fits.mem {l : Schedule} {u : Env} (hu : Fits l u) : u ∈ assignments l := by
  induction l generalizing u with
  | nil =>
    exact List.mem_singleton.mpr (funext fun i => hu.1 i (by simp))
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    have h : Fits l (setAt u i low) := by
      constructor
      · intro j hj
        by_cases he : i = j
        · simp [setAt,he]
        · have hn : ∀ b, (j,b) ∉ (i,t)::l := by
            intro b
            simp [hj b, Ne.symm he]
          simp [setAt,he,hu.1 j hn]
      · intro j hj
        by_cases he : i = j
        · simp [setAt,he]
        · simpa [setAt,he] using hu.2 j (List.mem_cons_of_mem _ hj)
    rw [assignments, List.mem_flatMap]
    refine ⟨_,ih h,?_⟩
    have e : setAt (setAt u i low) i (u i) = u := by
      funext j
      by_cases he : i = j <;> simp [setAt,he]
    have hm : ∀ d, (t = false → d ≠ high) →
        setAt (setAt u i low) i d ∈ extensions i t (setAt u i low) := by
      intro d hd
      cases t <;> cases d <;> simp [extensions] at hd ⊢
    have harg : t = false → u i ≠ high := by
      rintro rfl
      exact hu.2 _ (List.mem_cons_self ..)
    have hx := hm (u i) harg
    rw [e] at hx
    exact hx

theorem count_le (xs : List Env) (f : Env → Nat) :
    ∑ u ∈ xs.toFinset, f u ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : x ∈ xs.toFinset
    · rw [insert_eq_of_mem h]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add_left ih _

theorem witness_le {α : Type} (I : Finset α) (code : α → Env) (l : Schedule)
    (hi : Set.InjOn code (↑I : Set α)) (hf : ∀ a ∈ I, Fits l (code a))
    (f : Env → Nat) : ∑ a ∈ I, f (code a) ≤ integrate l f blank := by
  rw [← assignments_sum]
  refine le_trans ?_ (count_le _ _)
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact List.mem_toFinset.mpr (hf a ha).mem
  · exact fun _ _ _ => Nat.zero_le _

/-- Apply the exact inequality exported by the generated budget theorem.
Only occupied assignments need codes. -/
theorem witness_budget {α : Type} (I : Finset α) (code : α → Env) (a : Expr) (s : Nat)
    (hi : Set.InjOn code (↑I : Set α)) (hf : ∀ i ∈ I, Fits a.post (code i))
    (hb : ∀ u, 1002 * integrate a.post a.flat u ≤ 1004 * s ^ (a.degree + 1)) :
    1002 * ∑ i ∈ I, a.flat (code i) ≤ 1004 * s ^ (a.degree + 1) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (witness_le I code a.post hi hf a.flat)) (hb blank)

#print axioms witness_budget
end
end Uniform2754.EarlyReplay.Expr
