import VerifyInitialData
import VerifyInitialSignature
import InitialStateStackPointer
import ReadBufferExt

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv


theorem initialState_keygen_getByte_data (submission : Submission)
    (input : Input submission.sizes .keygen)
    (h : LayoutValid submission.layout submission.sizes (submission.image .keygen))
    (hsz : (submission.image .keygen).byteSize < MAX_PROGRAM_BYTES)
    (j : Nat) (hj : j < (submission.image .keygen).data.length) :
    (initialState submission .keygen input).getByte
      (BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen) + j)) =
        (submission.image .keygen).data[j] := by
  have hmem : (submission.layout.secretKey, 32) ∈
      layoutBuffers submission.layout submission.sizes := by simp [layoutBuffers]
  have hk := layout_buffer_rounded_end_le h hmem
  obtain ⟨hka, _⟩ := h.1 _ hmem
  simp only at hk hka
  have hal := dataBase_aligned (submission.image .keygen)
  have hfit := dataBase_add_length_le (submission.image .keygen) hsz
  have hmm := dataBase_le_memory (submission.image .keygen)
  unfold MEMORY_BYTES at hfit hmm
  have hlen : (submission.image .keygen).data.length < 2 ^ 62 := by
    unfold Image.byteSize MAX_PROGRAM_BYTES at hsz; omega
  have hlk : (bytes input).length = 32 := by simp [bytes]
  have hal8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen))).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show Riscv.dataBase (submission.image .keygen) < 2 ^ 64 by omega)]; omega
  have hb8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen))).toNat +
      (submission.image .keygen).data.length + 8 < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have haddr : BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen) + j) =
      BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen)) + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.secretKey (bytes input)
      (Riscv.dataBase (submission.image .keygen) + j) hka (by omega) (by omega) (by omega)
      (by rw [hlk]; exact Or.inr (Or.inr (by omega))),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal8 hb8 j hj]

theorem initialState_keygen_getByte_secretKey (submission : Submission)
    (input : Input submission.sizes .keygen)
    (h : LayoutValid submission.layout submission.sizes (submission.image .keygen))
    (j : Nat) (hj : j < 32) :
    (initialState submission .keygen input).getByte
      (BitVec.ofNat 64 (submission.layout.secretKey + j)) = input.extractLsb' (8 * j) 8 := by
  obtain ⟨ha, hs⟩ := h.1 (submission.layout.secretKey, 32) (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .keygen)
  unfold MEMORY_BYTES at hd
  simp only at ha hs
  have hlen : (bytes input).length = 32 := by simp [bytes]
  have hlt : submission.layout.secretKey < 2 ^ 64 := by omega
  have hal' : (BitVec.ofNat 64 submission.layout.secretKey).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact ha
  have hb' : (BitVec.ofNat 64 submission.layout.secretKey).toNat + (bytes input).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlen]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.secretKey + j) =
      BitVec.ofNat 64 submission.layout.secretKey + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

structure KeygenStart (submission : Submission) (input : Input submission.sizes .keygen)
    (s : MachineState) : Prop where
  secretKey : readBuffer s submission.layout.secretKey 32 = input
  sp : s.getReg .x2 = BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen))
  pc : s.pc = 4096#64
  data : ∀ j (hj : j < (submission.image .keygen).data.length),
    s.getByte (BitVec.ofNat 64 (Riscv.dataBase (submission.image .keygen) + j)) =
      (submission.image .keygen).data[j]

theorem keygenStart_initialState (submission : Submission)
    (input : Input submission.sizes .keygen)
    (h : LayoutValid submission.layout submission.sizes (submission.image .keygen))
    (hsz : (submission.image .keygen).byteSize < MAX_PROGRAM_BYTES) :
    KeygenStart submission input (initialState submission .keygen input) :=
  ⟨readBuffer_eq_of_bytes _ _ _ _ fun j hj =>
      initialState_keygen_getByte_secretKey submission input h j hj,
    ShrincsGolf.initialState_getReg_sp submission .keygen input,
    ShrincsGolf.initialState_pc submission .keygen input,
    fun j hj => initialState_keygen_getByte_data submission input h hsz j hj⟩

end ShrincsGolfCandidate.S2795.Machine.Base
