import Uniform2754IncompleteSideFlagShift
import Uniform2754IncompleteSidePackedPrice
namespace Uniform2754.SideEval.Wide.Four
open Alias29.Radix
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def liftPrice (k n a z : ℕ) := (z <<< 17) + a * move k n z

def charge (k a : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  2^17 * v i + a * prior k v i

def rounded (k a : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  (charge k a v i + (2^40-1)) / 2^40

variable {k n m a : ℕ} {v : ℕ → ℕ}

theorem room (ha : a ≤ 2^20) (hv : ∀ i < m*4, v i < 2^106)
    (i : ℕ) (hi : i < m*4) :
    charge k a v i + (2^40-1) < 2^(88+40) := by
  have h : prior k v i ≤ 2^106 := by
    unfold prior
    split
    · exact (hv _ (by omega)).le
    exact Nat.zero_le _
  have lim := Nat.mul_le_mul ha h
  have small := hv i hi
  unfold charge
  omega

theorem liftPriceEq (hk : k = 1 ∨ k = 2) (hm : m ≤ n) (ha : a ≤ 2^20)
    (hv : ∀ i < m*4, v i < 2^106) :
    roundUp 128 (m*4) 88 40 (liftPrice k n a (vec 128 (m*4) v)) =
      vec 128 (m*4) (rounded k a v) := by
  unfold liftPrice
  rw [moveEq hk hm (fun i hi => (hv i hi).trans (by decide)),
      Nat.shiftLeft_eq,mul_comm _ (2^17),times,times,plus]
  exact roundUpEq (by decide) (by decide) (room ha hv)

theorem roundedSize (ha : a ≤ 2^20) (hv : ∀ i < m*4, v i < 2^106)
    (i : ℕ) (hi : i < m*4) :
    rounded k a v i < 2^88 := by
  rw [rounded,Nat.div_lt_iff_lt_mul (by decide),←pow_add]
  exact room ha hv i hi

theorem ceilCharge (k a : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    charge k a v i ≤ rounded k a v i * 2^40 := by
  unfold rounded
  omega

#print axioms liftPriceEq
#print axioms roundedSize
end Uniform2754.SideEval.Wide.Four
