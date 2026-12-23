import Alias29Load

/-! UNTESTED. Byte noninterference for `writeBytesAsWords`: a byte whose containing aligned word is
not among the words written keeps its value. Covers all three program inputs, since each is a
sequence of such writes. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem getByte_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (src : Word) (hal : src.toNat % 8 = 0) (m b : Nat) (hb : b < 8)
    (hbound : src.toNat + 8 * m + b < 2 ^ 64)
    (h : ∀ k, 8 * k < bs.length → src + BitVec.ofNat 64 (8 * m) ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) := by
  rw [getByte_aligned_eq _ src hal m b hb hbound, getByte_aligned_eq _ src hal m b hb hbound,
    getMem_writeBytesAsWords_ne _ base bs _ h]

#print axioms getByte_writeBytesAsWords_ne
end ShrincsGolfCandidate.S2795.Machine.Base
