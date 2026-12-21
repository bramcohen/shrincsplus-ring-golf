import Uniform2754IncompleteD1Scatter

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below weightedLaneSum guard guardIff)
namespace Scatter

def weightSum (k : ℕ) (p : ℕ → Scatter) := foldNat (fun a => (p a).weight) k

theorem transferBelow {w x B : ℕ} (src : Below w B x) (pos : 0 < B)
    (n : ℕ) (p : Scatter) : Below w B (transfer w n p x) := by
  intro d
  rw [transfer,scatterShift,Uniform2754.SideEval.Wide.shiftDigit]
  split
  · rw [Nat.shiftRight_eq_div_pow]
    have eq (j z : ℕ) : digit w j (z / 2^(p.down*w)) = digit w (p.down+j) z := by
      rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul]
    rw [eq,scatterMaskDigit]
    split
    · exact src _
    exact pos
  exact pos

theorem packedRead {w n k x B : ℕ} (p : ℕ → Scatter)
    (src : Below w B x) (pos : 0 < B) (room : weightSum k p * B < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  apply packedDigit
  intro i
  rw [←scatterDot]
  rw [weightSum,foldNatSum,sum_mul] at room
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro a _
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt (transferBelow src pos n (p a) i))

theorem guardedRead {w n k x b : ℕ} (p : ℕ → Scatter)
    (hw : 0 < w) (hb : b ≤ w) (ok : guard w n b x = true)
    (room : weightSum k p * 2^b < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  exact packedRead p ((guardIff hw hb).mp ok).2 (by positivity) room d

#print axioms guardedRead
end Scatter
end Uniform2754.D1.Fresh
