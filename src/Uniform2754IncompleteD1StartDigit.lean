import Uniform2754IncompleteD1StartCheck
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option exponentiation.threshold 1024

theorem atDiagonal {q u i j : ℕ} (ok : startReady q u = true) (hi : i ≤ q) (hj : j ≤ q) :
    field 704 q (startRows q u) i j = if j = i then startField q u i else 0 := by
  have small (k : ℕ) (hk : k < q+1) : startField q u k < 2^704 :=
    (startSmallEq (show startSmall q u (q+1) = true by rw [startReady,Bool.and_eq_true] at ok; exact ok.1) k hk).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  have room (k : ℕ) (hk : k < q+1) : startField q u k < 2^((2*q+2)*704) :=
    (small k hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [field,startRows,diagonalWordEq]
  have step : i*(2*q+2) = i*(2*q+1)+i := Nat.mul_succ i (2*q+1)
  by_cases h : i ≤ j
  · have eq : i*(2*q+1)+j = i*(2*q+2)+(j-i) := by
      rw [step]
      omega
    rw [eq,←nestedDigit (by omega : j-i < 2*q+2),digitVec room (by omega : i < q+1)]
    split
    · rename_i e
      subst j
      rw [Nat.sub_self,digit,zero_mul,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (small i (by omega))]
    exact digitHigh (n:=1) (by simpa using small i (by omega)) (by omega)
  · have eq : i*(2*q+1)+j = (i-1)*(2*q+2)+(2*q+2+j-i) := by
      have e : (i-1)*(2*q+2)+(2*q+2) = i*(2*q+2) := by
        rw [←Nat.succ_mul,show (i-1).succ = i by omega]
      rw [step] at e
      omega
    rw [eq,←nestedDigit (by omega : 2*q+2+j-i < 2*q+2),
      digitVec room (by omega : i-1 < q+1),if_neg (by omega : j ≠ i)]
    exact digitHigh (n:=1) (by simpa using small (i-1) (by omega)) (by omega)

#print axioms atDiagonal
end Uniform2754.SideEval.Wide.Thinning
