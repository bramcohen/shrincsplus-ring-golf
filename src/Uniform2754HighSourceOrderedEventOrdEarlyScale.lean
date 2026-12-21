import Uniform2754HighSourceOrderedEventOrdEarlyWitness
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert the integer replay budget to the real window inequality.
A zero-weight witness needs neither a code nor a price bound. -/
namespace Uniform2754.EarlyReplay.Expr
open Digit Table Finset
open scoped Classical
noncomputable section

theorem scaled_budget {α : Type} (I : Finset α) (w : α → ℝ) (code : α → Env)
    (a : Expr) (s : ℕ) (hs : 0 < s)
    (hi : Set.InjOn code (↑(I.filter (fun i => w i ≠ 0)) : Set α))
    (hf : ∀ i ∈ I, w i ≠ 0 → Fits a.post (code i))
    (hw : ∀ i ∈ I, w i ≠ 0 → w i * (s : ℝ) ^ (a.degree + 1) ≤ a.flat (code i))
    (hb : ∀ u, 1002 * integrate a.post a.flat u ≤ 1004 * s ^ (a.degree + 1)) :
    (1002 / 1000 : ℝ) * ((∑ i ∈ I, w i) - 1) ≤ 2 / 1000 := by
  let J := I.filter (fun i => w i ≠ 0)
  have h := witness_budget J code a s hi
    (fun i h => hf i (mem_filter.mp h).1 (mem_filter.mp h).2) hb
  have h' : (1002 : ℝ) * ∑ i ∈ J, (a.flat (code i) : ℝ) ≤
      1004 * (s : ℝ) ^ (a.degree + 1) := by exact_mod_cast h
  have he : ∑ i ∈ J, w i = ∑ i ∈ I, w i := by
    exact sum_subset (filter_subset _ _) fun i hi hn =>
      Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  have hu : (1002 : ℝ) * (∑ i ∈ I, w i) ≤ 1004 := by
    apply le_of_mul_le_mul_right _ (show 0 < (s : ℝ) ^ (a.degree + 1) by positivity)
    rw [mul_assoc, ← he, sum_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i h =>
      hw i (mem_filter.mp h).1 (mem_filter.mp h).2) (by norm_num)) h'
  linarith

#print axioms scaled_budget
end
end Uniform2754.EarlyReplay.Expr
