import Uniform2754LightKernelWords

/-! UNTESTED. A slot inside a matrix field can be read by shifting the
original word once and masking just the requested digit. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightRows

def flatRead (stride bits k s v : Nat) :=
  if bits*s + bits ≤ stride then
    (v >>> (stride*k + bits*s)) &&& (2^bits-1)
  else AgeWords.read bits s (AgeWords.read stride k v)

theorem flatRead_eq (stride bits k s v : Nat) :
    flatRead stride bits k s v = AgeWords.read bits s (AgeWords.read stride k v) := by
  unfold flatRead
  split
  · rename_i fits
    have dv : 2^(bits*s)*2^bits ∣ (2:Nat)^stride := by
      rw [← Nat.pow_add]
      exact Nat.pow_dvd_pow 2 fits
    simp only [AgeWords.read, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    symm
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dv,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rfl

def flatSlot (M : Words) (k e l s : Nat) (h : Bool) (t : Fin 4) :=
  let v := M e l h t
  if e+l ≤ 5 then flatRead 14848 512 k s v else flatRead 22272 768 k s v

theorem flatSlot_eq (M : Words) (k e l s : Nat) (h : Bool) (t : Fin 4) :
    flatSlot M k e l s h t = readSlot M k e l s h t := by
  simp only [flatSlot, flatRead_eq, readSlot]

#print axioms flatSlot_eq
end Uniform2754.LightKernelWords
