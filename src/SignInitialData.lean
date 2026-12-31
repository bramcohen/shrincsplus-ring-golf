import VerifyInitialData

/-! UNTESTED. The sign counterpart of `VerifyInitialData`: the embedded image data at `dataBase`
and above survives both the secret key and the message writes. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem initialState_sign_getByte_data (submission : Submission)
    (input : Input submission.sizes .sign)
    (h : LayoutValid submission.layout submission.sizes (submission.image .sign))
    (hsz : (submission.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (j : Nat) (hj : j < (submission.image .sign).data.length) :
    (initialState submission .sign input).getByte
      (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign) + j)) =
        (submission.image .sign).data[j] := by
  obtain ⟨sk, message⟩ := input
  have hmk : (submission.layout.secretKey, 32) ∈
      layoutBuffers submission.layout submission.sizes := by simp [layoutBuffers]
  have hmm : (submission.layout.message, 32) ∈
      layoutBuffers submission.layout submission.sizes := by simp [layoutBuffers]
  have hk := layout_buffer_rounded_end_le h hmk
  have hmg := layout_buffer_rounded_end_le h hmm
  obtain ⟨hka, _⟩ := h.1 _ hmk
  obtain ⟨hma, _⟩ := h.1 _ hmm
  simp only at hk hmg hka hma
  have hal := dataBase_aligned (submission.image .sign)
  have hfit := dataBase_add_length_le (submission.image .sign) hsz
  have hmem := dataBase_le_memory (submission.image .sign)
  unfold MEMORY_BYTES at hfit hmem
  have hlen : (submission.image .sign).data.length < 2 ^ 62 := by
    unfold Image.byteSize MAX_PROGRAM_BYTES at hsz; omega
  have hlk : (bytes sk).length = 32 := by simp [bytes]
  have hlm : (bytes message).length = 32 := by simp [bytes]
  have hal8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign))).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show Riscv.dataBase (submission.image .sign) < 2 ^ 64 by omega)]; omega
  have hb8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign))).toNat +
      (submission.image .sign).data.length + 8 < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have haddr : BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign) + j) =
      BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign)) + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.message (bytes message)
      (Riscv.dataBase (submission.image .sign) + j) hma (by omega) (by omega) (by omega)
      (by rw [hlm]; exact Or.inr (Or.inr (by omega))),
    getByte_writeBytesAsWords_ne_range _ submission.layout.secretKey (bytes sk)
      (Riscv.dataBase (submission.image .sign) + j) hka (by omega) (by omega) (by omega)
      (by rw [hlk]; exact Or.inr (Or.inr (by omega))),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal8 hb8 j hj]

#print axioms initialState_sign_getByte_data
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
