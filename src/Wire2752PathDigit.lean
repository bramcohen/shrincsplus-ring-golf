import Wire2752Read
import Wire2752PathLayout

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the low digit that the machine path splice saves for path
field `i` is the low 104 bits of `Sig2752`'s path field `144 + i`.
* `low_digit_shift`: if `a = r + B * h` with `B = 2^p * (2^n * 2^e)` then
  `a / 2^p % 2^n = r / 2^p % 2^n` (a bit window that lies below `B` ignores the high part).
* `pack_path_low`: `((pack s).extractLsb' (16648 + 104 i) 104).toNat = (fields s)[144 + i] % 2^104`
  for `i < 36` (the 36 path fields end exactly at bit 20,392 = 8 * 2,549).
* `sibling_path_low`: for any machine state `st` and record base `a`, the low 104 bits of
  `PathUnpack.sibling pathLayout (pack s) st a i` read as a number are
  `(fields s)[144 + i] % 2^104`.
Together with `PathUnpackRows.run` (the saved value is `sibling ..`) the machine splice
on the real 2,752 input `pack s` stores the low digit of `Sig2752`'s path field `144 + i`.
Not claimed: that the image's own code runs this splice (the image's `unpack` is a descriptor
loop `expand`, 160 words, which does not import or contain `PathUnpack.program`).
The hypotheses are jointly satisfiable: only `k`, `s`, `i < 36` and arbitrary `st`, `a`. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
open Alias29.U2752.Wire
set_option autoImplicit false

theorem low_digit_shift (a r h p n e : Nat) (ha : a = r + 2^p * (2^n * 2^e) * h) :
    a / 2^p % 2^n = r / 2^p % 2^n := by
  have hr : a = r + 2^p * (2^n * (2^e * h)) := by
    rw [ha, Nat.mul_assoc, Nat.mul_assoc]
  rw [hr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p), Nat.add_mul_mod_self_left]

theorem pack_path_low (k : Fin 4) (s : Sig2752 k) (i : Fin 36) :
    ((pack s).extractLsb' (16648 + 104 * i.val) 104).toNat = (fields s).getD (144 + i.val) 0 % 2^104 := by
  obtain ⟨e, _, _⟩ := Wire.pack_toNat s
  obtain ⟨a, b, c, _⟩ := Wire.desc_path k i
  obtain ⟨ps, pw⟩ := pathRow_start k i
  rw [ps] at b
  rw [pw] at c
  have hlen : 144 + i.val < (Wire.layout k).length := by rw [Wire.layout_length]; omega
  obtain ⟨d1, _⟩ := Wire.decode (Wire.bounded_fields k s) (144 + i.val) hlen
  rw [← b, ← c] at d1
  have hi := i.isLt
  have h8 : (256:Nat)^2549 = 2^(8*2549) := by rw [Nat.pow_mul]
  have hB : (256:Nat)^2549 = 2^(16648 + 104 * i.val) * (2^104 * 2^(3640 - 104 * i.val)) := by
    rw [h8, ← Nat.pow_add, ← Nat.pow_add,
      show 8*2549 = 16648 + 104 * i.val + (104 + (3640 - 104 * i.val)) by omega]
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [hB] at e
  rw [low_digit_shift _ _ _ _ _ _ e]
  exact d1

theorem sibling_path_low (k : Fin 4) (s : Sig2752 k) (st : MachineState) (a : Nat) (i : Fin 36) :
    ((sibling pathLayout (pack s) st a i).extractLsb' 0 104).toNat =
      (fields s).getD (144 + i.val) 0 % 2^104 := by
  have h := sibling_low pathLayout (pack s) st a i
  rw [pathLayout_n, pathLayout_p] at h
  rw [h]
  exact pack_path_low k s i

#print axioms low_digit_shift
#print axioms pack_path_low
#print axioms sibling_path_low
end Alias29.U2752.PathUnpack
