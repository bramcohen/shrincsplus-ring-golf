import Uniform2754IncompleteSideEligibility
import Uniform2754IncompleteD1ClassFold
import Uniform2754IncompleteD1LaneSum

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (ones laneMask maskEq digitVec digitHigh digitLand vecBound)

/-- Repeat a selector across all packed copies of a row of length t. -/
def stripeMask (w t n : ℕ) (allow : ℕ → Bool) :=
  ones (t*w) n * foldNat (fun i => if allow i then (2^w-1) <<< (i*w) else 0) t

theorem stripeLane (w t n : ℕ) (allow : ℕ → Bool) :
    stripeMask w t n allow = laneMask w t n allow := by
  rw [stripeMask,laneMask,foldNatSum,Uniform2754.SideEval.Wide.vec,Alias29.Radix.encode]
  apply congrArg (ones (t*w) n * ·)
  apply sum_congr rfl
  intro i _
  split
  · rw [Nat.shiftLeft_eq,Nat.mul_comm i w,pow_mul]
  simp

theorem stripeKeep {w t : ℕ} (hw : 0 < w) (ht : 0 < t) (n : ℕ) (allow : ℕ → Bool) (x i : ℕ) :
    digit w i (x &&& stripeMask w t n allow) =
      if i < n*t ∧ allow (i%t) then digit w i x else 0 := by
  have room (d : ℕ) (_ : d < n*t) :
      (if allow (d%t) then 2^w-1 else 0) < 2^w := by
    have : 0 < (2:ℕ)^w := by positivity
    split <;> omega
  rw [digitLand,stripeLane,maskEq hw ht]
  by_cases h : i < n*t
  · rw [digitVec room h]
    cases e : allow (i%t)
    · simp
    simp only [if_true,h,and_self,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  rw [digitHigh (vecBound room) (by omega : n*t ≤ i)]
  simp [h]

#print axioms stripeKeep
end Uniform2754.D1.Fresh
