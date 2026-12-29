import Uniform2752InteriorBandDotAdd

/-! Pair the consecutive blocks of a price vector and its
coefficient vector without moving entries between lags. -/
namespace Uniform2752InteriorBandTransport
open Finset
set_option autoImplicit false

theorem dot_append (a b r s : List ℕ) (h : a.length = r.length) :
    dot (a ++ b) (r ++ s) = dot a r + dot b s := by
  induction a generalizing r with
  | nil => cases r <;> simp_all [dot]
  | cons x a ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      simp only [List.cons_append,dot,ih r (by simpa using h),add_assoc]

theorem dot_blocks (a r : ℕ → List ℕ) (k : ℕ)
    (ok : ∀ i < k, (a i).length = (r i).length) :
    ((List.range k).flatMap a).length = ((List.range k).flatMap r).length ∧
    dot ((List.range k).flatMap a) ((List.range k).flatMap r) =
      ∑ i ∈ range k, dot (a i) (r i) := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    obtain ⟨len,eq⟩ := ih (fun i hi => ok i (by omega))
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,
      List.flatMap_singleton,List.flatMap_singleton,sum_range_succ,dot_append _ _ _ _ len,eq]
    simp [len,ok k (by omega)]

theorem sum_scan (g : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun s i => s + g i) 0 = ∑ i ∈ range k, g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      sum_range_succ,ih]

#print axioms dot_blocks
end Uniform2752InteriorBandTransport
