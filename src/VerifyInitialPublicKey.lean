import VerifyInitialMessage

/-! UNTESTED. In the initial state of the verify program every byte of the supplied public key
sits at the layout's public key offset: only the signature is written after it, and it is
disjoint. -/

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

#print axioms initialState_verify_getByte_publicKey
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
