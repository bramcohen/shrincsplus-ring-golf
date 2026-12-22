import Uniform2754IncompleteSideDigitVec
import Alias29Alphabet
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def extractLow (n k z : ℕ) :=
  z % 2^(n*16) &&& ((2^k-1) * ones 16 n)

theorem extractLowEq (n k z : ℕ) (hk : k ≤ 16) :
    extractLow n k z = vec 16 n (fun i => digit 16 i z % 2^k) := by
  have small (i) (_ : i < n) : digit 16 i z < 2^16 := Nat.mod_lt _ (by decide)
  have lim (i) (_ : i < n) : 2^k-1 < (2:ℕ)^16 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  rw [extractLow,←vecDigit,onesEq _ _ (by decide),times]
  simp only [mul_one]
  rw [band small lim]
  exact same fun _ _ => Nat.and_two_pow_sub_one_eq_mod _ _

theorem field (a i t : ℕ) (ht : t < 4) :
    digit 16 i (a >>> (4*t)) % 2^4 =
      _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word a i) t := by
  have e : 65536 = (16:ℕ)^t * 16^(4-t) := by rw [←pow_add,Nat.add_sub_of_le ht.le]; decide
  have d : (16:ℕ) ∣ 16^(4-t) := dvd_pow_self _ (by omega)
  delta _root_.Alias29.Alphabet.digit _root_.Alias29.Alphabet.word
  rw [digit,Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^4 ∣ 2^16),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm (2^(4*t)),
    e,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ d,Nat.div_div_eq_div_mul,
    Nat.mul_comm 16 i,pow_mul (2:ℕ) 4 t]
  rfl

def column (n t a : ℕ) := extractLow n 4 (a >>> (4*t))

theorem columnEq (n t a : ℕ) (ht : t < 4) :
    column n t a = vec 16 n (fun i =>
      _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word a i) t) := by
  rw [column,extractLowEq _ _ _ (by decide)]
  exact same fun i _ => field a i t ht

#print axioms columnEq
end Uniform2754.SideEval.Wide.RankColumn
