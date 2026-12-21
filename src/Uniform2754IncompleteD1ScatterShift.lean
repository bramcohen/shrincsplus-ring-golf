import Uniform2754IncompleteSideEligibility
import Uniform2754IncompleteD1ClassFold

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitLand shiftDigit digitHigh digitVec vec vecBound)

def scatterMask (w n bits : ℕ) :=
  foldNat (fun j => if bits.testBit j then (2^w-1) * (2^w)^j else 0) n

theorem scatterMaskEq (w n bits : ℕ) :
    scatterMask w n bits = vec w n (fun j => if bits.testBit j then 2^w-1 else 0) := by
  rw [scatterMask,foldNatSum,vec,_root_.Alias29.Radix.encode]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem scatterMaskDigit (w n bits x j : ℕ) :
    digit w j (x &&& scatterMask w n bits) =
      if j < n ∧ bits.testBit j = true then digit w j x else 0 := by
  have room (i : ℕ) (_ : i < n) : (if bits.testBit i then 2^w-1 else 0) < 2^w := by
    have : 0 < (2:ℕ)^w := by positivity
    split <;> omega
  rw [digitLand,scatterMaskEq]
  by_cases h : j < n
  · rw [digitVec room h]
    cases e : bits.testBit j
    · simp
    simp only [if_true,h,and_self,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  rw [digitHigh (vecBound room) (by omega : n ≤ j)]
  simp [h]

def scatterShift (w n bits down up x : ℕ) :=
  ((x &&& scatterMask w n bits) >>> (down*w)) <<< (up*w)

theorem scatterShiftDigit (w n bits down up x d : ℕ) :
    digit w d (scatterShift w n bits down up x) =
      ∑ j ∈ range n, if bits.testBit j = true ∧ down ≤ j ∧ j-down+up = d
        then digit w j x else 0 := by
  rw [scatterShift,shiftDigit]
  by_cases h : up ≤ d
  · rw [if_pos h,Nat.shiftRight_eq_div_pow]
    have e (z : ℕ) : digit w (d-up) (z / 2^(down*w)) = digit w (down+(d-up)) z := by
      rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul]
    rw [e,scatterMaskDigit]
    have iff (j : ℕ) : (bits.testBit j = true ∧ down ≤ j ∧ j-down+up = d) ↔
        (j = down+(d-up) ∧ bits.testBit j = true) := by
      constructor
      · rintro ⟨bit,l,r⟩
        exact ⟨by omega,bit⟩
      · rintro ⟨eq,bit⟩
        exact ⟨bit,by omega,by omega⟩
    simp only [iff,ite_and,sum_ite_eq',mem_range]
  rw [if_neg h]
  symm
  apply sum_eq_zero
  intro j _
  rw [if_neg (by omega)]

#print axioms scatterShiftDigit
end Uniform2754.D1.Fresh
