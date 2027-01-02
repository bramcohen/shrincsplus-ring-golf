import VerifierPathDivideLast
import PathMemory2752

/-! Relate the last machine record and the x26 flag to the signature
codec. This assumes the incoming dividend for field 179. -/
namespace Alias29.U2752.Verifier.PathDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 25000

def stride (k : Fin 4) := Wire.highStart (Wire.layout k) 179

def incoming (k : Fin 4) (b : Bytes 2752) := b.toNat / 256^2549 / stride k

theorem product : ∀ k : Fin 4, 0 < stride k ∧ 33536 * stride k = highProduct k := by
  decide +kernel

theorem out_of_range (k : Fin 4) (b : Bytes 2752) :
    Wire.unpack k b = none ↔ 33536 ≤ incoming k b := by
  rw [Wire.unpack_eq_none_iff, incoming, Nat.le_div_iff_mul_le (product k).1,
    Nat.le_div_iff_mul_le (by decide : 0 < 256^2549), (product k).2, Nat.mul_comm]

variable {s t : MachineState} {k : Fin 4} {b : Bytes 2752}

theorem Stored.residual (r : Stored s t (incoming k b)) :
    t.getReg .x26 ≠ 0 ↔ Wire.unpack k b = none := by
  rw [ne_eq, r.zero, not_lt, out_of_range]

private theorem last_low (input : readBuffer s 80 2752 = b) :
    Combine.low 104 (s.getMem 2616) (s.getMem 2624) = b.toNat % 256^2549 / 2^20288 % 2^104 := by
  have lo : s.getMem 2616 = b.extractLsb' 20288 64 :=
    PathMemory.at_word input (j := 317) (by decide)
  have hi : s.getMem 2624 = b.extractLsb' 20352 64 :=
    PathMemory.at_word input (j := 318) (by decide)
  have split : (256 : Nat)^2549 = 2^20288 * 2^104 := by decide +kernel
  rw [Combine.low, lo, hi, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show b.toNat / 2^20352 = b.toNat / 2^20288 / 2^64 by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add],
    split, Nat.mod_mul_right_div_self, Nat.mod_mod]
  generalize b.toNat / 2^20288 = n
  omega

theorem Stored.packed (sig : Wire.Sig2752 k) (r : Stored s t (incoming k (Wire.pack sig)))
    (input : readBuffer s 80 2752 = Wire.pack sig) :
    Combine.record t (Combine.slot 0x5000 35) = (Wire.fields sig).getD 179 0 := by
  have digits : ∀ k : Fin 4, (pathRow k.val).getD 140 0 = 33536 ∧
      (pathRow k.val).getD 141 0 = 20288 ∧ (pathRow k.val).getD 142 0 = 104 :=
    by decide +kernel
  have h := Wire.image_read_path k sig 35
  change Wire.descRead ((pathRow k.val).getD 140 0) ((pathRow k.val).getD 141 0)
    ((pathRow k.val).getD 142 0) _ _ (stride k) = (Wire.fields sig).getD 179 0 at h
  rw [(digits k).1, (digits k).2.1, (digits k).2.2] at h
  rw [r.field, last_low input, Nat.mul_comm _ (2^104)]
  exact h

end Alias29.U2752.Verifier.PathDivide
