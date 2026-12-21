import Uniform2754IncompleteD1ClassFold
import Uniform2754IncompleteSideDigitVec

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (vec coeff guard guardIff vecDigit)

def reverseRates (w n : ℕ) (rate : ℕ → ℕ) :=
  foldNat (fun i => rate (n-1-i) * (2^w)^i) n

def rateDot (w n x y : ℕ) :=
  ((x * y) >>> ((n-1)*w)) &&& ((1 <<< w)-1)

theorem rateDotEq {w n x b : ℕ} (rate : ℕ → ℕ) (hw : 0 < w) (hb : b ≤ w)
    (src : guard w n b x = true) (pos : 0 < n) {limit : ℕ}
    (cap : n*n*(2^b * limit) < 2^w) (bounded : ∀ i < n, rate i ≤ limit) :
    rateDot w n x (reverseRates w n rate) = ∑ i ∈ range n, digit w i x * rate i := by
  obtain ⟨small,below⟩ := (guardIff hw hb).mp src
  have eq := (vecDigit w n x).trans (Nat.mod_eq_of_lt small)
  have rev : reverseRates w n rate = vec w n (fun i => rate (n-1-i)) := by
    rw [reverseRates,foldNatSum,vec,_root_.Alias29.Radix.encode]
  have room (i : ℕ) (_ : i < n) (j : ℕ) (_ : j < n) :
      n*n*(digit w i x * rate (n-1-j)) < 2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (below i).le (bounded _ (by omega)))) cap
  rw [rateDot,rev]
  conv_lhs => lhs; lhs; lhs; rw [←eq]
  rw [coeff w n (fun i => digit w i x) (fun i => rate (n-1-i)) pos room]
  apply sum_congr rfl
  intro i hi
  rw [show n-1-(n-1-i) = i by have := mem_range.mp hi; omega]

-- Padded fields may name masks without a cached price.
def sparseRates (w n x : ℕ) (rate : ℕ → ℕ) :=
  reverseRates w n (fun i => if digit w i x = 0 then 0 else rate i)

theorem sparseRateDotEq {w n x b : ℕ} (rate : ℕ → ℕ) (hw : 0 < w) (hb : b ≤ w)
    (src : guard w n b x = true) (pos : 0 < n) {limit : ℕ}
    (cap : n*n*(2^b * limit) < 2^w) (bounded : ∀ i < n, rate i ≤ limit) :
    rateDot w n x (sparseRates w n x rate) = ∑ i ∈ range n, digit w i x * rate i := by
  have le (i : ℕ) (hi : i < n) :
      (if digit w i x = 0 then 0 else rate i) ≤ limit := by
    split
    · exact Nat.zero_le _
    exact bounded i hi
  rw [sparseRates,rateDotEq _ hw hb src pos cap le]
  apply sum_congr rfl
  intro i _
  by_cases h : digit w i x = 0 <;> simp [h]

#print axioms sparseRateDotEq
#print axioms rateDotEq
end Uniform2754.D1.Fresh
