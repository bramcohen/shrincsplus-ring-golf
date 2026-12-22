import Uniform2754IncompleteD1RowEstimate
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem mergeStrict {α : Type} (s : Finset α) (q : ℕ) (m : α → ℕ → ℕ) (j : ℕ) :
    ∑ a ∈ s, strictThin q (m a) j = strictThin q (fun k => ∑ a ∈ s, m a k) j := by
  unfold strictThin
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  split
  · rw [mul_sum]
  simp

theorem strictMono {q : ℕ} {x y : ℕ → ℕ} (h : ∀ k ≤ q, 0 < k → x k ≤ y k) (j : ℕ) :
    strictThin q x j ≤ strictThin q y j := by
  apply sum_le_sum
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  split
  · exact Nat.mul_le_mul_left _ (h k le (by omega))
  exact le_rfl

theorem batchStrict {α : Type} (s : Finset α) (m : α → ℕ → ℕ)
    {q n shift x i j : ℕ} (hq : q ≤ 28) (hd : shift ≤ 176)
    (ok : checkEstimate q n shift x = true) (hi : i < n) (hj : j ≤ q)
    (cover : ∀ k ≤ q, 0 < k → ∑ a ∈ s, m a k ≤ mass q (field 704 q x i) k) :
    ∑ a ∈ s, strictThin q (m a) j ≤
      2^shift * mass q (field 704 q (estimate q n shift x) i) j := by
  rw [mergeStrict]
  exact (strictMono cover j).trans (estimateLe hq hd ok hi hj)

theorem batchScaled {α : Type} (s : Finset α) (m : α → ℕ → ℕ) (w : α → ℕ → ℕ)
    {q n shift x i j : ℕ} (hq : q ≤ 28) (hd : shift ≤ 176)
    (ok : checkEstimate q n shift x = true) (hi : i < n) (hj : j ≤ q)
    (cover : ∀ k ≤ q, 0 < k → ∑ a ∈ s, m a k * w a k ≤ field 704 q x i k) :
    ∑ a ∈ s, strictThin q (fun k => mass q (m a) k * w a k) j ≤
      2^shift * mass q (field 704 q (estimate q n shift x) i) j := by
  refine batchStrict s (fun a k => mass q (m a) k * w a k) hq hd ok hi hj ?_
  intro k hk pos
  simp only [mass,mul_assoc,←mul_sum]
  exact Nat.mul_le_mul_left _ (cover k hk pos)

#print axioms batchScaled
end Uniform2754.SideEval.Wide.Thinning
