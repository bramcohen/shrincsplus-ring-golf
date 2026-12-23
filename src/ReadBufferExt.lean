import Alias29Query

/-! UNTESTED. Extensionality of `readBuffer`: if each byte at the buffer address equals the
matching byte of `x`, the little-endian read returns `x`. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem readBuffer_eq_of_bytes (s : MachineState) (base n : Nat) (x : Bytes n)
    (h : ∀ j, j < n → s.getByte (BitVec.ofNat 64 (base + j)) = x.extractLsb' (8 * j) 8) :
    readBuffer s base n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_getLsbD s base n i hi, h (i / 8) (by omega)]
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdivmod : 8 * (i / 8) + i % 8 = i := by omega
  simp [BitVec.getLsbD_extractLsb', hlt8, hdivmod]

theorem readBuffer_getByte_eq (s : MachineState) (base n j : Nat) (hj : j < n) :
    s.getByte (BitVec.ofNat 64 (base + j)) = (readBuffer s base n).extractLsb' (8 * j) 8 :=
  (readBuffer_extractByte s base n j hj).symm

#print axioms readBuffer_eq_of_bytes
end ShrincsGolfCandidate.S2795.Machine.Base
