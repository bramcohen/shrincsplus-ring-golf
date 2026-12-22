import Uniform2754IncompleteD1BlockDigit
import Uniform2754IncompleteD1LaneSum

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below guard digitHigh weightedLaneSum)

/-- Dot a price vector against all t columns at once. Rows occupy t*w bits. -/
def blockDot (w t n x : ℕ) (p : ℕ → ℕ) :=
  rateDot (t*w) n x (reverseRates (t*w) n p)

theorem blockDotEq {w t n x b limit : ℕ} (p : ℕ → ℕ)
    (hw : 0 < w) (ht : 0 < t) (hb : b ≤ w) (pos : 0 < n)
    (src : guard (t*w) n ((t-1)*w+b) x = true) (fields : Below w (2^b) x)
    (cap : n*n*(2^b * limit) < 2^w) (bounded : ∀ i < n, p i ≤ limit)
    (d : ℕ) (hd : d < t) :
    digit w d (blockDot w t n x p) =
      ∑ i ∈ range n, p i * digit w (i*t+d) x := by
  have width : t*w = (t-1)*w+w := by
    rw [←Nat.succ_mul,show (t-1).succ = t by omega]
  have big : n*n*(2^((t-1)*w+b) * limit) < 2^(t*w) := by
    conv_rhs => rw [width,pow_add]
    rw [pow_add]
    refine lt_of_eq_of_lt ?_ (Nat.mul_lt_mul_of_pos_left cap (by positivity : 0 < (2:ℕ)^((t-1)*w)))
    ac_rfl
  have room (j : ℕ) :
      (∑ i ∈ range n, p i * digit w j (digit (t*w) i x)) < 2^w := by
    refine lt_of_le_of_lt ?_ cap
    apply le_trans (b := ∑ _i ∈ range n, 2^b * limit)
    · apply sum_le_sum
      intro i hi
      rw [mul_comm]
      apply Nat.mul_le_mul _ (bounded i (mem_range.mp hi))
      by_cases h : j < t
      · rw [innerDigit h]
        exact (fields _).le
      rw [digitHigh (by exact Nat.mod_lt _ (by positivity) : digit (t*w) i x < 2^(t*w)) (by omega)]
      exact Nat.zero_le _
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n pos)
  rw [blockDot,rateDotEq p (Nat.mul_pos ht hw) (by omega) src pos big bounded]
  simp_rw [Nat.mul_comm (digit (t*w) _ x)]
  rw [weightedLaneSum _ _ _ w room]
  simp only [innerDigit hd]

#print axioms blockDotEq
end Uniform2754.D1.Fresh
