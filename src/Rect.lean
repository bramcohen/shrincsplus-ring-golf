import Outer
import BucketJoint
namespace Alt131.Bucket
open Short2755.Primary
set_option exponentiation.threshold 100000
set_option maxHeartbeats 4000000

-- A quotient decomposes uniquely into the carried index and public residue.
-- The rectangle contains three invalid cells at its upper edge.
theorem cell (y k : ℕ) (hk : k < N) :
    let s := (k+y/524288)%5
    let u := k/5
    u ≤ Q ∧ u*5+rem5 s y = k ∧ u < count (rem5 s y) := by
  have h := split.1
  unfold count rem5
  dsimp only
  split <;> omega

theorem recoverCell (y u : ℕ) (s : Fin 5) (hu : u < count (rem5 s.val y)) :
    let k := u*5+rem5 s.val y
    k < N ∧ k/5 = u ∧ (k+y/524288)%5 = s.val := by
  have h := split.1
  have hs := s.isLt
  unfold count rem5 at *
  dsimp only
  split at hu <;> omega

def cells (y : ℕ) (f : ℕ → Fin 5 → ℚ) : ℚ :=
  (∑ u ∈ Finset.range (Q+1), ∑ s : Fin 5,
     if u < count (rem5 s.val y) then f u s else 0) / N
def rectangle (f : ℕ → Fin 5 → ℚ) : ℚ :=
  (∑ u ∈ Finset.range (Q+1), ∑ s : Fin 5, f u s) / (5*((Q:ℚ)+1))

-- f may even select just the last bucket. This compares total masses only.
theorem dominate (y : ℕ) (f : ℕ → Fin 5 → ℚ) (hf : ∀ u s, 0 ≤ f u s) :
    cells y f ≤ allowance * rectangle f := by
  have hh : (1:ℚ)/N ≤ allowance * (1/(5*((Q:ℚ)+1))) := by decide +kernel
  have hw : (0:ℚ) ≤ 1/N := by positivity
  have he : (∑ u ∈ Finset.range (Q+1), ∑ s : Fin 5,
     if u < count (rem5 s.val y) then f u s else 0) ≤
      ∑ u ∈ Finset.range (Q+1), ∑ s : Fin 5, f u s := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun s _ => ?_
    split
    · exact le_rfl
    · exact hf u s
  have hp : 0 ≤ ∑ u ∈ Finset.range (Q+1), ∑ s : Fin 5, f u s :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun s _ => hf u s
  unfold cells rectangle
  rw [div_eq_mul_one_div _ (N : ℚ), div_eq_mul_one_div _ (5*((Q:ℚ)+1)), mul_left_comm allowance]
  exact mul_le_mul he hh hw hp
#print axioms dominate
end Alt131.Bucket
