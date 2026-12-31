import VerifyInitialMessage

/-! UNTESTED. In the initial state of the sign program every byte of the supplied secret key sits
at the layout's secret key offset: the message is written after it and, being disjoint, leaves
its bytes alone. -/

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

#print axioms initialState_sign_getByte_secretKey
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
