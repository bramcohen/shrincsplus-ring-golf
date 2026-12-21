import Uniform2754HighSourceOrderedEventOrdEarlyFactors

/-! Inputs emitted by the replay can drop zero branches. Test coverage
in elimination order, after applying a verified permutation of the
source tables. -/
namespace Uniform2754.EarlyReplay
open Table
noncomputable section

def align : List Table → List Table → Bool
  | [], [] => true
  | x::xs, y::ys => covers x y && align xs ys
  | _, _ => false

theorem align_bound (k : ℕ) (u : Env) {xs ys : List Table} (h : align xs ys) :
    normalized k u xs ≤ normalized k u ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [align]
  | cons x xs ih =>
    cases ys with
    | nil => simp [align] at h
    | cons y ys =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      have hx : (read u x : ℝ) / k ≤ (read u y : ℝ) / k :=
        div_le_div_of_nonneg_right (by exact_mod_cast read_covers u x y ha) (by positivity)
      have ht := ih hb
      unfold normalized at ht ⊢
      simp only [List.map_cons,List.prod_cons]
      exact mul_le_mul hx ht (List.prod_nonneg (by simp; intros; positivity)) (by positivity)

-- Structural recursion lets the kernel check the small index permutations.
def insertId (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertId x ys

def sortIds : List ℕ → List ℕ
  | [] => []
  | x::xs => insertId x (sortIds xs)

theorem insert_perm (x : ℕ) (xs : List ℕ) : (insertId x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insertId]
    split
    · exact List.Perm.refl _
    exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sort_perm (xs : List ℕ) : (sortIds xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insert_perm x (sortIds xs)).trans (List.Perm.cons x ih)

def reorder (xs : List Table) (is : List ℕ) :=
  is.map fun i => xs[i]?.getD (.val 0)

theorem reorder_perm (xs : List Table) (is : List ℕ)
    (h : sortIds is = List.range xs.length) : xs.Perm (reorder xs is) := by
  have hp := sort_perm is
  rw [h] at hp
  have hr : reorder xs (List.range xs.length) = xs := by
    apply List.ext_getElem
    · simp [reorder]
    intro i hi hj
    simp [reorder,List.getElem?_eq_getElem hj]
  have ht : (reorder xs (List.range xs.length)).Perm (reorder xs is) := hp.map _
  rw [hr] at ht
  exact ht

theorem aligned_bound (k : ℕ) (u : Env) (xs : List Table) (a : Expr) (is : List ℕ)
    (hp : sortIds is = List.range xs.length) (h : align (reorder xs is) a.factors) :
    normalized k u xs ≤ normalized k u a.factors := by
  rw [normalized_perm k u (reorder_perm xs is hp)]
  exact align_bound k u h

#print axioms aligned_bound
end
end Uniform2754.EarlyReplay
