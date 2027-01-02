import VerifyInitialMessage
import ReadBufferExt
import VerifyInitialData
import InitialStateStackPointer

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv


theorem initialState_verify_getByte_publicKey (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hps : DisjointBuffers (submission.layout.publicKey, 16)
      (submission.layout.signature, submission.sizes.signature))
    (j : Nat) (hj : j < 16) :
    (initialState submission .verify input).getByte
      (BitVec.ofNat 64 (submission.layout.publicKey + j)) = input.2.1.extractLsb' (8 * j) 8 := by
  obtain ⟨message, pk, sig⟩ := input
  obtain ⟨hap, hsp⟩ := h.1 (submission.layout.publicKey, 16) (by simp [layoutBuffers])
  obtain ⟨has, hss⟩ := h.1 (submission.layout.signature, submission.sizes.signature)
    (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .verify)
  unfold MEMORY_BYTES at hd
  simp only at hap hsp has hss
  unfold DisjointBuffers at hps
  simp only at hps
  have hlp : (bytes pk).length = 16 := by simp [bytes]
  have hls : (bytes sig).length = submission.sizes.signature := by simp [bytes]
  have hrs := range_of_disjoint (a := submission.layout.publicKey + j) hap has (by omega)
    (by omega) (by omega) hps
  have hal' : (BitVec.ofNat 64 submission.layout.publicKey).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show submission.layout.publicKey < 2 ^ 64 by omega)]; exact hap
  have hb' : (BitVec.ofNat 64 submission.layout.publicKey).toNat + (bytes pk).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlp]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.publicKey + j) =
      BitVec.ofNat 64 submission.layout.publicKey + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.signature (bytes sig)
      (submission.layout.publicKey + j) has (by omega) (by omega) (by omega)
      (by rw [hls]; exact hrs),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

theorem initialState_verify_readBuffer_signature (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify)) :
    readBuffer (initialState submission .verify input) submission.layout.signature
      submission.sizes.signature = input.2.2 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_signature submission input h j hj

theorem initialState_verify_readBuffer_publicKey (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hps : DisjointBuffers (submission.layout.publicKey, 16)
      (submission.layout.signature, submission.sizes.signature)) :
    readBuffer (initialState submission .verify input) submission.layout.publicKey 16 =
      input.2.1 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_publicKey submission input h hps j hj

theorem initialState_verify_readBuffer_message (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hmp : DisjointBuffers (submission.layout.message, 32) (submission.layout.publicKey, 16))
    (hms : DisjointBuffers (submission.layout.message, 32)
      (submission.layout.signature, submission.sizes.signature)) :
    readBuffer (initialState submission .verify input) submission.layout.message 32 =
      input.1 :=
  readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
    initialState_verify_getByte_message submission input h hmp hms j hj

structure VerifyStart (submission : Submission) (input : Input submission.sizes .verify)
    (s : MachineState) : Prop where
  message : readBuffer s submission.layout.message 32 = input.1
  publicKey : readBuffer s submission.layout.publicKey 16 = input.2.1
  signature : readBuffer s submission.layout.signature submission.sizes.signature = input.2.2
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .verify).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify) + j)) =
      (submission.image .verify).data[j]

theorem verifyStart_initialState (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hsz : (submission.image .verify).byteSize < MAX_PROGRAM_BYTES)
    (hmp : DisjointBuffers (submission.layout.message, 32) (submission.layout.publicKey, 16))
    (hms : DisjointBuffers (submission.layout.message, 32)
      (submission.layout.signature, submission.sizes.signature))
    (hps : DisjointBuffers (submission.layout.publicKey, 16)
      (submission.layout.signature, submission.sizes.signature)) :
    VerifyStart submission input (initialState submission .verify input) :=
  ⟨initialState_verify_readBuffer_message submission input h hmp hms,
    initialState_verify_readBuffer_publicKey submission input h hps,
    initialState_verify_readBuffer_signature submission input h,
    ShrincsGolf.initialState_getReg_sp submission .verify input,
    ShrincsGolf.initialState_pc submission .verify input,
    fun j hj => initialState_verify_getByte_data submission input h hsz j hj⟩

end ShrincsGolfCandidate.S2795.Machine.Base
