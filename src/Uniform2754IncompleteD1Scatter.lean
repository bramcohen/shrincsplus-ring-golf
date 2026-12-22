import Uniform2754IncompleteD1ScatterShift
import Uniform2754IncompleteD1LaneSum

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (weightedLaneSum Below)

structure Scatter where
  bits : ℕ
  down : ℕ
  up : ℕ
  weight : ℕ

namespace Scatter

def route (p : Scatter) (j d : ℕ) :=
  if p.bits.testBit j = true ∧ p.down ≤ j ∧ j-p.down+p.up = d then p.weight else 0

def transfer (w n : ℕ) (p : Scatter) (x : ℕ) :=
  scatterShift w n p.bits p.down p.up x

theorem transferDigit (w n : ℕ) (p : Scatter) (x d : ℕ) :
    p.weight * digit w d (transfer w n p x) =
      ∑ j ∈ range n, route p j d * digit w j x := by
  rw [transfer,scatterShiftDigit,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [route]
  split <;> simp

def packed (w n k : ℕ) (p : ℕ → Scatter) (x : ℕ) :=
  foldNat (fun a => (p a).weight * transfer w n (p a) x) k

def matrix (k : ℕ) (p : ℕ → Scatter) (j d : ℕ) :=
  foldNat (fun a => route (p a) j d) k

theorem scatterDot (w n k : ℕ) (p : ℕ → Scatter) (x d : ℕ) :
    (∑ a ∈ range k, (p a).weight * digit w d (transfer w n (p a) x)) =
      ∑ j ∈ range n, matrix k p j d * digit w j x := by
  simp only [transferDigit,matrix,foldNatSum,sum_mul]
  exact sum_comm

theorem packedDigit {w n k : ℕ} (p : ℕ → Scatter) (x : ℕ)
    (room : ∀ d, (∑ j ∈ range n, matrix k p j d * digit w j x) < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  rw [packed,foldNatSum,weightedLaneSum]
  · exact scatterDot _ _ _ _ _ _
  intro i
  rw [scatterDot]
  exact room i

#print axioms packedDigit
end Scatter
end Uniform2754.D1.Fresh
