import Uniform2754IncompleteSideEligibility
namespace Uniform2754.SideEval.Wide.Four
open Alias29.Radix
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def free (k i : ℕ) := if k = 1 then decide (i%2 = 0) else decide (i < 2)

def prior (k : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  if k ≤ i ∧ free k ((i-k)%4) = true then v (i-k) else 0

def move (k n z : ℕ) := (z &&& laneMask 128 4 n (free k)) <<< (k*128)

variable {k n m : ℕ} {v : ℕ → ℕ}

theorem maskAt {i : ℕ} (hi : i < n*4) (z : ℕ) :
    digit 128 i (z &&& laneMask 128 4 n (free k)) =
      if free k (i%4) then digit 128 i z else 0 := by
  split
  · rename_i h
    exact maskKeeps (by decide) (by decide) _ hi h z
  rename_i h
  have bd (j : ℕ) (_ : j < n*4) :
      (if free k (j%4) then 2^128-1 else 0) < 2^128 := by split <;> decide
  rw [digitLand,maskEq (by decide) (by decide),digitVec bd hi,if_neg h,Nat.and_zero]

theorem moveEq (hk : k = 1 ∨ k = 2) (hm : m ≤ n) (hv : ∀ i < m*4, v i < 2^128) :
    move k n (vec 128 (m*4) v) = vec 128 (m*4) (prior k v) := by
  by_cases zero : m = 0
  · simp [zero,move,vec,encode]
  let z := vec 128 (m*4) v
  let y := z &&& laneMask 128 4 n (free k)
  have bound : y < 2^(m*4*128) := lt_of_le_of_lt Nat.and_le_left (vecBound hv)
  have top : y < 2^((m*4-k)*128) := by
    have repr := (vecDigit 128 (m*4) y).trans (Nat.mod_eq_of_lt bound)
    rw [shorter (Nat.sub_le (m*4) k) (by
      intro i hi
      by_cases out : m*4 ≤ i
      · exact digitHigh bound out
      have off : ¬ free k (i%4) = true := by
        unfold free
        split <;> simp only [decide_eq_true_eq] <;> omega
      exact (maskAt (k := k) (n := n) (i := i) (by omega) z).trans (if_neg off))] at repr
    rw [←repr]
    exact vecBound fun i _ => Nat.mod_lt _ (by decide)
  have limit : move k n z < 2^(m*4*128) := by
    change y <<< (k*128) < _
    rw [Nat.shiftLeft_eq]
    refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right top (by positivity)) ?_
    rw [←pow_add,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have repr := (vecDigit 128 (m*4) _).trans (Nat.mod_eq_of_lt limit)
  refine repr.symm.trans (same ?_)
  intro i hi
  change digit 128 i (y <<< (k*128)) = _
  rw [shiftDigit,prior]
  by_cases le : k ≤ i
  · rw [if_pos le,maskAt (n := n) (i := i-k) (k := k) (by omega) z]
    simp only [z,digitVec hv (show i-k < m*4 by omega),le,true_and]
  simp [le]

#print axioms moveEq
end Uniform2754.SideEval.Wide.Four
