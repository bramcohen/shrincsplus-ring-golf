import Uniform2754IncompleteD1ScatterRoom
import Uniform2754IncompleteD1JumpDigits

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (weightedLaneSum)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily (jumpUnit)
namespace Scatter

def edge (b j : ℕ) (p : Scatter) :=
  if p.bits.testBit j = true ∧ p.down ≤ j then (2^b)^(j-p.down+p.up) else 0

theorem edgeDigit {b : ℕ} (hb : 0 < b) (p : Scatter) (j d : ℕ) :
    p.weight * digit b d (edge b j p) = route p j d := by
  rw [edge,route]
  split
  · rename_i h
    rw [jumpUnit b hb]
    simp [h.1,h.2,eq_comm]
  rename_i h
  rw [if_neg (fun ht => h ⟨ht.1,ht.2.1⟩)]
  simp

def column (b k : ℕ) (p : ℕ → Scatter) (j : ℕ) :=
  foldNat (fun a => (p a).weight * edge b j (p a)) k

theorem columnDigit {b k : ℕ} (hb : 0 < b) (p : ℕ → Scatter)
    (room : weightSum k p < 2^b) (j d : ℕ) :
    digit b d (column b k p j) = matrix k p j d := by
  rw [column,foldNatSum,weightedLaneSum]
  · simp only [matrix,foldNatSum,edgeDigit hb]
  intro i
  rw [weightSum,foldNatSum] at room
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro a _
  rw [edgeDigit hb,route]
  split <;> simp

#print axioms columnDigit
end Scatter
end Uniform2754.D1.Fresh
