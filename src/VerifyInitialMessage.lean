import GetByteWriteRange
import VerifyInitialSignature

/-! UNTESTED. In the initial state of the verify program every byte of the supplied message sits
at the layout's message offset. The message is written first; the public key and signature
writes come later and, being disjoint from it, leave its bytes alone. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- A byte inside buffer `(x, n)` is untouched by a later write at `base` of `len` bytes when the
buffers are disjoint and both starts are 8-aligned. -/
theorem range_of_disjoint {x n base len a : Nat} (hx : x % 8 = 0) (hb : base % 8 = 0)
    (hn : 0 < n) (hax : x ≤ a) (ha2 : a < x + n)
    (hd : n = 0 ∨ len = 0 ∨ x + n ≤ base ∨ base + len ≤ x) :
    len = 0 ∨ a < base ∨ base + 8 * ((len + 7) / 8) ≤ a := by
  rcases hd with h | h | h | h
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl (by omega))
  · have := ShrincsGolf.round8_end_le hb hx h
    exact Or.inr (Or.inr (by omega))

theorem initialState_verify_getByte_message (submission : Submission)
    (input : Input submission.sizes .verify)
    (h : LayoutValid submission.layout submission.sizes (submission.image .verify))
    (hmp : DisjointBuffers (submission.layout.message, 32) (submission.layout.publicKey, 16))
    (hms : DisjointBuffers (submission.layout.message, 32)
      (submission.layout.signature, submission.sizes.signature))
    (j : Nat) (hj : j < 32) :
    (initialState submission .verify input).getByte
      (BitVec.ofNat 64 (submission.layout.message + j)) = input.1.extractLsb' (8 * j) 8 := by
  obtain ⟨message, pk, sig⟩ := input
  obtain ⟨ham, hsm⟩ := h.1 (submission.layout.message, 32) (by simp [layoutBuffers])
  obtain ⟨hap, hsp⟩ := h.1 (submission.layout.publicKey, 16) (by simp [layoutBuffers])
  obtain ⟨has, hss⟩ := h.1 (submission.layout.signature, submission.sizes.signature)
    (by simp [layoutBuffers])
  have hd := dataBase_le_memory (submission.image .verify)
  unfold MEMORY_BYTES at hd
  simp only at ham hsm hap hsp has hss
  unfold DisjointBuffers at hmp hms
  simp only at hmp hms
  have hlp : (bytes pk).length = 16 := by simp [bytes]
  have hls : (bytes sig).length = submission.sizes.signature := by simp [bytes]
  have hlm : (bytes message).length = 32 := by simp [bytes]
  have hrs := range_of_disjoint (a := submission.layout.message + j) ham has (by omega)
    (by omega) (by omega) hms
  have hrp := range_of_disjoint (a := submission.layout.message + j) ham hap (by omega)
    (by omega) (by omega) hmp
  have hal' : (BitVec.ofNat 64 submission.layout.message).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show submission.layout.message < 2 ^ 64 by omega)]
    exact ham
  have hb' : (BitVec.ofNat 64 submission.layout.message).toNat + (bytes message).length + 8
      < 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlm]; omega
  have haddr : BitVec.ofNat 64 (submission.layout.message + j) =
      BitVec.ofNat 64 submission.layout.message + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  unfold initialState
  simp only [inputBuffers, List.foldl, getByte_setReg]
  rw [getByte_writeBytesAsWords_ne_range _ submission.layout.signature (bytes sig)
      (submission.layout.message + j) has (by omega) (by omega) (by omega)
      (by rw [hls]; exact hrs),
    getByte_writeBytesAsWords_ne_range _ submission.layout.publicKey (bytes pk)
      (submission.layout.message + j) hap (by omega) (by omega) (by omega)
      (by rw [hlp]; exact hrp),
    haddr, getByte_writeBytesAsWords_eq _ _ _ hal' hb' j (by omega)]
  simp [bytes, hj]

#print axioms initialState_verify_getByte_message
end ShrincsGolfCandidate.S2795.Machine.Base

-- rss41001
