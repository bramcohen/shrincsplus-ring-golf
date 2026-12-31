import VerifyInitialData

/-! UNTESTED. The keygen counterpart of `VerifyInitialData`: the embedded image data at `dataBase`
and above survives the single secret key write. -/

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

#print axioms initialState_keygen_getByte_data
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
