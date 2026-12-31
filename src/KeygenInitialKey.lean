import VerifyInitialSignature

/-! UNTESTED. In the initial state of the keygen program every byte of the supplied secret key
sits at the layout's secret key offset: it is the only buffer written after the image data. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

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

#print axioms initialState_keygen_getByte_secretKey
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
