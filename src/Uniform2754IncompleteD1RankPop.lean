import Uniform2754IncompleteD1LaneSum
import Uniform2754IncompleteSideDigitVec
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def pop (n x : ℕ) := digit 16 (n-1) (x * ones 16 n)

theorem popEq {n : ℕ} (pos : 0 < n) (small : n < 2^16) (f : ℕ → ℕ)
    (bits : ∀ i < n, f i ≤ 1) : pop n (vec 16 n f) = ∑ i ∈ range n, f i := by
  let v := fun i => ones 16 n <<< (i*16)
  have high (j : ℕ) : digit 16 j (ones 16 n) ≤ 1 := by
    rw [onesEq _ _ (by decide)]
    by_cases h : j < n
    · rw [digitVec (by intros; decide) h]
    · rw [digitHigh (vecBound (by intros; decide)) (by omega)]
      decide
  have bound (j i : ℕ) : digit 16 j (v i) ≤ 1 := by
    unfold v
    rw [shiftDigit]
    split
    · exact high _
    · decide
  have room (j : ℕ) : ∑ i ∈ range n, f i * digit 16 j (v i) < 2^16 := by
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      exact (Nat.mul_le_mul (bits _ (mem_range.mp hi)) (bound _ _)).trans (by decide)
    · simpa using small
  have e : vec 16 n f * ones 16 n = ∑ i ∈ range n, f i * v i := by
    rw [vec,_root_.Alias29.Radix.encode,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold v
    rw [Nat.shiftLeft_eq,Nat.mul_comm i 16,pow_mul]
    ac_rfl
  rw [pop,e,weightedLaneSum _ f v _ room]
  apply sum_congr rfl
  intro i hi
  have le := mem_range.mp hi
  unfold v
  rw [shiftDigit,if_pos (by omega : i ≤ n-1),onesEq _ _ (by decide),
    digitVec (by intros; decide) (by omega : n-1-i < n),mul_one]

#print axioms popEq
end Uniform2754.SideEval.Wide.RankColumn
