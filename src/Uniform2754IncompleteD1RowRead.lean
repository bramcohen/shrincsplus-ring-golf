import Uniform2754IncompleteD1ScaledRows
import Uniform2754IncompleteSideEligibility
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Move between a whole-row index and the flattened field offset. -/
theorem nestedDigit {w k j : ℕ} (hj : j < k) (i x : ℕ) :
    digit w j (digit (k*w) i x) = digit w (i*k+j) x := by
  have e : k*w = j*w+(k-j)*w := by rw [←Nat.add_mul,Nat.add_sub_of_le hj.le]
  have dvd : 2^w ∣ (2:ℕ)^((k-j)*w) :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  unfold digit
  rw [show (2:ℕ)^(k*w) = 2^(j*w)*2^((k-j)*w) by rw [←pow_add,←e],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,Nat.div_div_eq_div_mul,
    ←pow_add,add_mul,Nat.mul_assoc]

def rowMask (w q n : ℕ) := ones ((2*q+1)*w) n * ((2^w-1) * ones w (q+1))

theorem maskDigit {w q n i j : ℕ} (hw : 0 < w) (hi : i < n) (hj : j ≤ q) :
    digit w (i*(2*q+1)+j) (rowMask w q n) = 2^w-1 := by
  have width : 0 < (2*q+1)*w := by positivity
  have low : 2^w-1 < (2:ℕ)^w := Nat.sub_lt (by positivity) (by decide)
  have room : (2^w-1) * ones w (q+1) < (2:ℕ)^((2*q+1)*w) := by
    rw [seedEq hw]
    exact (vecBound (fun _ _ => low)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  rw [←nestedDigit (by omega : j < 2*q+1),rowMask,mul_comm (ones _ n),digitSeed width hi room,
    digitSeed hw (by omega) low]

#print axioms maskDigit
end Uniform2754.SideEval.Wide.Thinning
