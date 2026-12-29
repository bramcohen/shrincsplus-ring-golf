import Uniform2752InteriorBandTransport
import Mathlib

/-! A dot product evaluates each contribution to the coefficient
row exactly once, in its own weight class. -/
namespace Uniform2752InteriorBandTransport
open Finset
set_option autoImplicit false

theorem add_shape (r : List ℕ) (k v : ℕ) : (addAt r k v).length = r.length := by
  induction r generalizing k with
  | nil => simp [addAt]
  | cons x r ih => cases k <;> simp [addAt,ih]

theorem dot_add (a r : List ℕ) (k v : ℕ) (h : k < r.length) :
    dot a (addAt r k v) = dot a r + a.getD k 0 * v := by
  induction r generalizing k a with
  | nil => simp at h
  | cons x r ih =>
    cases a with
    | nil => simp [dot,List.getD]
    | cons y a =>
      cases k with
      | zero => simp [addAt,dot,List.getD]; ring
      | succ k =>
        rw [addAt,dot,dot,ih _ _ (by simpa using h)]
        simp [List.getD,add_assoc]

theorem dot_fold (a : List ℕ) (f : List ℕ → ℕ → List ℕ) (g : ℕ → ℕ)
    (m : ℕ) (step : ∀ i < m, ∀ r : List ℕ, r.length = 8 →
      (f r i).length = 8 ∧ dot a (f r i) = dot a r + g i)
    (r : List ℕ) (len : r.length = 8) :
    ((List.range m).foldl f r).length = 8 ∧
    dot a ((List.range m).foldl f r) = dot a r + ∑ i ∈ range m, g i := by
  induction m with
  | zero => simp [len]
  | succ m ih =>
    obtain ⟨size,eq⟩ := ih (fun i hi => step i (by omega))
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,sum_range_succ]
    obtain ⟨s,e⟩ := step m (by omega) _ size
    exact ⟨s,by rw [e,eq,add_assoc]⟩

theorem dot_coeff (a : List ℕ) (n : ℕ) (z : ℤ) :
    (coeff n z).length = 8 ∧
    dot a (coeff n z) = ∑ i ∈ range 8, ∑ x ∈ range (2^i+1),
      a.getD (kind i x) 0 * entry n z i x := by
  have zero : dot a [0,0,0,0,0,0,0,0] = 0 := by
    suffices ∀ k, dot a (List.replicate k 0) = 0 from this 8
    intro k
    induction k generalizing a with
    | zero => cases a <;> simp [dot]
    | succ k ih => cases a <;> simp [List.replicate_succ,dot,ih]
  rw [← zero_add (∑ i ∈ range 8, _)]
  nth_rw 1 [← zero]
  unfold coeff
  apply dot_fold _ _ _ _ _ _ (by decide)
  intro i _ r len
  apply dot_fold _ _ _ _ _ _ len
  intro x _ v hv
  have lt : kind i x < v.length := by unfold kind; split <;> omega
  exact ⟨(add_shape ..).trans hv,dot_add _ _ _ _ lt⟩

#print axioms dot_coeff
end Uniform2752InteriorBandTransport
