import ReadBufferExt
import Alias29Load

/-! UNTESTED. Round trip: reading a typed buffer back after `writeBytesAsWords` of its bytes at an
aligned, in-bounds address returns the value, for any length including a partial last word. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem readBuffer_writeBytesAsWords (s : MachineState) (address n : Nat) (x : Bytes n)
    (hal : address % 8 = 0) (hbound : address + n + 8 < 2 ^ 64) :
    readBuffer (s.writeBytesAsWords (BitVec.ofNat 64 address) (bytes x)) address n = x := by
  apply readBuffer_eq_of_bytes
  intro j hj
  have hlen : (bytes x).length = n := by simp [bytes]
  have hlt : address < 2 ^ 64 := by omega
  have hal' : (BitVec.ofNat 64 address).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hal
  have hb' : (BitVec.ofNat 64 address).toNat + (bytes x).length + 8 < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlen]; omega
  have haddr : BitVec.ofNat 64 (address + j) =
      BitVec.ofNat 64 address + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

#print axioms readBuffer_writeBytesAsWords
end ShrincsGolfCandidate.S2795.Machine.Base
