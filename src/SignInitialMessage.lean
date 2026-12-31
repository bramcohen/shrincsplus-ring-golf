import VerifyInitialData

/-! UNTESTED. In the initial state of the sign program every byte of the supplied message sits at
the layout's message offset: the message is the final write, after the secret key. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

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

#print axioms initialState_sign_getByte_message
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
