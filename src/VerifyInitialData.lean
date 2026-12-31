import GetByteWriteRange
import VerifyInitialSignature
import BufferAddressNoWrap
import DataBaseFit

/-! UNTESTED. In the initial state of the verify program the embedded image data sits at
`dataBase` and above, untouched by the three input writes: every valid-layout buffer, rounded up to
whole words, ends at or below `dataBase`. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem initialState_verify_getByte_data (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hsz : (submission.image .verify).byteSize < MAX_PROGRAM_BYTES)
    (j : Nat) (hj : j < (submission.image .verify).data.length) :
    (initialState submission .verify input).getByte
      (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify) + j)) =
        (submission.image .verify).data[j] := by
  obtain ⟨message, pk, sig⟩ := input
  have hmem3 : (submission.layout.message, 32) ∈ layoutBuffers submission.layout submission.sizes :=
    by simp [layoutBuffers]
  have hmem2 : (submission.layout.publicKey, 16) ∈
      layoutBuffers submission.layout submission.sizes := by simp [layoutBuffers]
  have hmem1 : (submission.layout.signature, submission.sizes.signature) ∈
      layoutBuffers submission.layout submission.sizes := by simp [layoutBuffers]
  have hm := layout_buffer_rounded_end_le h hmem3
  have hp := layout_buffer_rounded_end_le h hmem2
  have hs := layout_buffer_rounded_end_le h hmem1
  obtain ⟨_, hsb⟩ := h.1 _ hmem1
  obtain ⟨hpa, _⟩ := h.1 _ hmem2
  obtain ⟨hsa, _⟩ := h.1 _ hmem1
  obtain ⟨hma, _⟩ := h.1 _ hmem3
  simp only at hm hp hs hpa hsa hsb hma
  have hal := dataBase_aligned (submission.image .verify)
  have hfit := dataBase_add_length_le (submission.image .verify) hsz
  have hmem := dataBase_le_memory (submission.image .verify)
  unfold MEMORY_BYTES at hfit hmem
  have hlen : (submission.image .verify).data.length < 2 ^ 62 := by
    unfold Image.byteSize MAX_PROGRAM_BYTES at hsz; omega
  have hlp : (bytes pk).length = 16 := by simp [bytes]
  have hls : (bytes sig).length = submission.sizes.signature := by simp [bytes]
  have hlm : (bytes message).length = 32 := by simp [bytes]
  have hal8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify))).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show Riscv.dataBase (submission.image .verify) < 2 ^ 64 by omega)]; omega
  have hb8 : (BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify))).toNat +
      (submission.image .verify).data.length + 8 < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have haddr : BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify) + j) =
      BitVec.ofNat 64 (Riscv.dataBase (submission.image .verify)) +
        BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.signature (bytes sig)
      (Riscv.dataBase (submission.image .verify) + j) hsa (by omega) (by omega) (by omega)
      (by rw [hls]; exact Or.inr (Or.inr (by omega))),
    getByte_writeBytesAsWords_ne_range _ submission.layout.publicKey (bytes pk)
      (Riscv.dataBase (submission.image .verify) + j) hpa (by omega) (by omega) (by omega)
      (by rw [hlp]; exact Or.inr (Or.inr (by omega))),
    getByte_writeBytesAsWords_ne_range _ submission.layout.message (bytes message)
      (Riscv.dataBase (submission.image .verify) + j) hma (by omega) (by omega) (by omega)
      (by rw [hlm]; exact Or.inr (Or.inr (by omega))),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal8 hb8 j hj]

#print axioms initialState_verify_getByte_data
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
