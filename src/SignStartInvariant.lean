import VerifyInitialMessage
import VerifyInitialData
import SignInitialData
import InitialStateStackPointer
import ReadBufferExt

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv


theorem initialState_sign_getByte_secretKey (submission : Submission)
    (input : Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hkm : DisjointBuffers (submission.layout.secretKey, 32) (submission.layout.message, 32))
    (j : Nat) (hj : j < 32) :
    (initialState submission .sign input).getByte
      (BitVec.ofNat 64 (submission.layout.secretKey + j)) = input.1.extractLsb' (8 * j) 8 := by
  obtain ⟨sk, message⟩ := input
  obtain ⟨hak, hsk⟩ := h.1 (submission.layout.secretKey, 32) (by simp [layoutBuffers])
  obtain ⟨ham, hsm⟩ := h.1 (submission.layout.message, 32) (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .sign)
  unfold MEMORY_BYTES at hd
  simp only at hak hsk ham hsm
  unfold DisjointBuffers at hkm
  simp only at hkm
  have hlk : (bytes sk).length = 32 := by simp [bytes]
  have hlm : (bytes message).length = 32 := by simp [bytes]
  have hrm := range_of_disjoint (a := submission.layout.secretKey + j) hak ham (by omega)
    (by omega) (by omega) hkm
  have hal' : (BitVec.ofNat 64 submission.layout.secretKey).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show submission.layout.secretKey < 2 ^ 64 by omega)]; exact hak
  have hb' : (BitVec.ofNat 64 submission.layout.secretKey).toNat + (bytes sk).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlk]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.secretKey + j) =
      BitVec.ofNat 64 submission.layout.secretKey + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.message (bytes message)
      (submission.layout.secretKey + j) ham (by omega) (by omega) (by omega)
      (by rw [hlm]; exact hrm),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

theorem initialState_sign_getByte_message (submission : Submission)
    (input : Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (j : Nat) (hj : j < 32) :
    (initialState submission .sign input).getByte
      (BitVec.ofNat 64 (submission.layout.message + j)) = input.2.extractLsb' (8 * j) 8 := by
  obtain ⟨sk, message⟩ := input
  obtain ⟨ha, hs⟩ := h.1 (submission.layout.message, 32) (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .sign)
  unfold MEMORY_BYTES at hd
  simp only at ha hs
  have hlen : (bytes message).length = 32 := by simp [bytes]
  have hal' : (BitVec.ofNat 64 submission.layout.message).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show submission.layout.message < 2 ^ 64 by omega)]; exact ha
  have hb' : (BitVec.ofNat 64 submission.layout.message).toNat + (bytes message).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.message + j) =
      BitVec.ofNat 64 submission.layout.message + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

structure SignStart (submission : Submission) (input : Input submission.sizes .sign)
    (s : MachineState) : Prop where
  secretKey : readBuffer s submission.layout.secretKey 32 = input.1
  message : readBuffer s submission.layout.message 32 = input.2
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .sign).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign) + j)) =
      (submission.image .sign).data[j]

theorem signStart_initialState (submission : Submission)
    (input : Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hsz : (submission.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (hkm : DisjointBuffers (submission.layout.secretKey, 32) (submission.layout.message, 32)) :
    SignStart submission input (initialState submission .sign input) :=
  ⟨readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_sign_getByte_secretKey submission input h hkm j hj,
    readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_sign_getByte_message submission input h j hj,
    ShrincsGolf.initialState_getReg_sp submission .sign input,
    ShrincsGolf.initialState_pc submission .sign input,
    fun j hj => initialState_sign_getByte_data submission input h hsz j hj⟩

end ShrincsGolfCandidate.S2795.Machine.Base
