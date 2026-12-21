import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! A weighted cover can use overlapping sets of histories. A history needs
one paying child at each step, even when several choices could realize it. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
noncomputable section
variable {D K : Type}

theorem sum_cover (U : Finset D) (B : Finset K) (child : K → Finset D)
    (pay : D → ℚ) (bill : K → D → ℚ)
    (nn : ∀ b ∈ B, ∀ d ∈ child b, 0 ≤ bill b d)
    (hit : ∀ d ∈ U, ∃ b ∈ B, d ∈ child b ∧ pay d ≤ bill b d) :
    (∑ d ∈ U, pay d) ≤ ∑ b ∈ B, ∑ d ∈ child b, bill b d := by
  let f := fun d b => if d ∈ child b then bill b d else 0
  calc
    _ ≤ ∑ d ∈ U, ∑ b ∈ B, f d b := by
      apply sum_le_sum
      intro d hd
      obtain ⟨b,hb,m,h⟩ := hit d hd
      have h' : pay d ≤ f d b := by simpa [f,m] using h
      refine h'.trans (single_le_sum (f := f d) ?_ hb)
      intro c hc
      unfold f
      split
      · exact nn _ hc _ ‹_›
      · exact le_rfl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      unfold f
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ m => (mem_filter.mp m).2)
        (fun d hd _ => nn b hb d hd)

variable (stop : ℕ) (fee : ℕ → D → ℚ) (mass : D → ℚ)

def suffix (t : ℕ) (d : D) := (∏ u ∈ Ico t stop, fee u d) * mass d

theorem path_cover (nodes : ℕ → K → Finset D) (cap : ℕ → K → ℚ)
    (positive : ∀ d, 0 ≤ mass d) (nonneg : ∀ t < stop, ∀ d, 0 ≤ fee t d)
    (leaf : ∀ k, (∑ d ∈ nodes stop k, mass d) ≤ cap stop k)
    (step : ∀ t < stop, ∀ k, ∃ B : Finset (K × ℚ),
      (∀ b ∈ B, 0 ≤ b.2) ∧
      (∀ d ∈ nodes t k, ∃ b ∈ B, d ∈ nodes (t+1) b.1 ∧ fee t d ≤ b.2) ∧
      (∑ b ∈ B, b.2 * cap (t+1) b.1) ≤ cap t k)
    (t : ℕ) (ht : t ≤ stop) (k : K) :
    (∑ d ∈ nodes t k, suffix stop fee mass t d) ≤ cap t k := by
  induction ht using Nat.decreasingInduction generalizing k with
  | self => simpa [suffix] using leaf k
  | of_succ t lt ih =>
    obtain ⟨B,nn,hit,bound⟩ := step t lt k
    have pos (d : D) : 0 ≤ suffix stop fee mass (t+1) d :=
      mul_nonneg (prod_nonneg fun u hu => nonneg u (mem_Ico.mp hu).2 d) (positive d)
    refine (sum_cover (nodes t k) B (fun b => nodes (t+1) b.1)
      (suffix stop fee mass t) (fun b d => b.2 * suffix stop fee mass (t+1) d)
      (fun b hb d _ => mul_nonneg (nn b hb) (pos d)) ?_).trans ?_
    · intro d hd
      obtain ⟨b,hb,m,h⟩ := hit d hd
      refine ⟨b,hb,m,?_⟩
      unfold suffix
      have eq : Ico t stop = insert t (Ico (t+1) stop) := by
        ext u
        simp only [mem_insert,mem_Ico]
        omega
      rw [eq,prod_insert (by simp),mul_assoc]
      exact mul_le_mul_of_nonneg_right h (pos d)
    · refine le_trans ?_ bound
      apply sum_le_sum
      intro b hb
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (ih b.1) (nn b hb)

#print axioms path_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
