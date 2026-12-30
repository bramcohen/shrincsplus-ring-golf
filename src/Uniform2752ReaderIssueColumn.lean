import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! ReaderIssueBuckets2752 §4. A column with the specified suffix
counts partitions the old rank interval, including zero buckets. -/
namespace Uniform2752.Reuse.Mask.LogRows.Column
set_option autoImplicit false

inductive Select : List ℕ → ℕ → ℕ → ℕ → Prop where
  | here {r n ns} : r < n → Select (n :: ns) r 0 r
  | later {r n ns i q} : n ≤ r → Select ns (r-n) i q → Select (n :: ns) r (i+1) q

theorem exists_digit {ns : List ℕ} {r : ℕ} (h : r < ns.sum) :
    ∃ i q, Select ns r i q := by
  induction ns generalizing r with
  | nil => simp at h
  | cons n ns ih =>
    rw [List.sum_cons] at h
    by_cases e : r < n
    · exact ⟨_,_,.here e⟩
    obtain ⟨i,q,b⟩ := ih (r := r-n) (by omega)
    exact ⟨_,_,.later (by omega) b⟩

theorem residual {ns : List ℕ} {r i q : ℕ} (a : Select ns r i q) :
    ∃ n, ns[i]? = some n ∧ q < n ∧ (ns.take i).sum + q = r := by
  induction a with
  | here h => exact ⟨_,rfl,h,by simp⟩
  | later e _ ih =>
    obtain ⟨n,read,b,eq⟩ := ih
    exact ⟨n,read,b,by rw [List.take_succ_cons, List.sum_cons]; omega⟩

theorem unique {ns : List ℕ} {r i q j p : ℕ} (a : Select ns r i q) (b : Select ns r j p) :
    i = j ∧ q = p := by
  induction a generalizing j p with
  | here h =>
    cases b with
    | here => exact ⟨rfl,rfl⟩
    | later => omega
  | later e _ ih =>
    cases b with
    | here => omega
    | later _ sub =>
      obtain ⟨rfl,rfl⟩ := ih sub
      exact ⟨rfl,rfl⟩

end Uniform2752.Reuse.Mask.LogRows.Column
