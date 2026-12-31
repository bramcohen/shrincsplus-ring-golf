import ReadBufferExt
import Alias29Load
import DataBaseMono

/-! UNTESTED. In the initial state of the verify program every byte of the supplied signature sits
at the layout's signature offset, for any signature length. The signature is the last buffer
written, so nothing later overwrites it; `setReg` leaves memory alone. Alignment and bounds come
from `LayoutValid`. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem getByte_setReg (s : MachineState) (r : Reg) (v : Word) (a : Word) :
    (s.setReg r v).getByte a = s.getByte a := by
  unfold MachineState.getByte
  simp

theorem initialState_verify_getByte_signature (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (j : Nat) (hj : j < submission.sizes.signature) :
    (initialState submission .verify input).getByte
      (BitVec.ofNat 64 (submission.layout.signature + j)) =
        input.2.2.extractLsb' (8 * j) 8 := by
  obtain ⟨message, pk, sig⟩ := input
  obtain ⟨ha, hs⟩ := h.1 (submission.layout.signature, submission.sizes.signature)
    (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .verify)
  unfold MEMORY_BYTES at hd
  have h64 : 2 ^ 24 < 2 ^ 64 := by decide
  simp only at ha hs
  have hlen : (bytes sig).length = submission.sizes.signature := by simp [bytes]
  have hlt : submission.layout.signature < 2 ^ 64 := by omega
  have hal' : (BitVec.ofNat 64 submission.layout.signature).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact ha
  have hb' : (BitVec.ofNat 64 submission.layout.signature).toNat + (bytes sig).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlen]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.signature + j) =
      BitVec.ofNat 64 submission.layout.signature + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

#print axioms initialState_verify_getByte_signature
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
