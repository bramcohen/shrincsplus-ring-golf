import SignLogHeadChain2752
import WordMem

/-! Word-level facts for the move propositions of the S11 seek invariant
(docs/reduction/SignLogSeekInvariant2752.md on bramcohen/astra-w18-seek). A 32-bit read
depends only on its aligned doubleword. The frame fields read by `Installed` lie at or above
0x101000 and avoid the root STEP / CUR doubleword 0x101058, which `Keep` omits. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {s t : MachineState}

/-- A 32-bit pointer read is fixed by its aligned doubleword. -/
theorem rd_congr {a : Word} (e : t.getMem (alignToDword a) = s.getMem (alignToDword a)) :
    Append.pointer t a = Append.pointer s a := by
  simp only [Append.pointer,WordMem.getWord32_eq,MachineState.getMem] at e ⊢
  rw [e]

/-- The aligned doubleword of field c of heap frame i. -/
theorem frame_align (i c : ℕ) (hi : i < 128) (hc : c < 64) :
    (alignToDword (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c)).toNat =
      0x101000+64*i+c-c%8 := by
  rw [alignToDword_toNat,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 0x101000+64*i < 2^64),Nat.mod_eq_of_lt (by omega : c < 2^64),
    Nat.mod_eq_of_lt (by omega : 0x101000+64*i+c < 2^64)]
  omega

/-- Kept frame fields: any frame at or above 0x101000, any offset below 64, except the
root word at offsets 24 to 31. -/
theorem frame_kept (i c : ℕ) (lo : 1 ≤ i) (hi : i < 128) (hc : c < 64)
    (avoid : i ≠ 1 ∨ c < 24 ∨ 32 ≤ c) :
    0x101000 ≤ (alignToDword (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c)).toNat ∧
      alignToDword (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) ≠ 0x101058 := by
  have e := frame_align i c hi hc
  refine ⟨by omega,fun eq => ?_⟩
  rw [eq] at e
  change 0x101058 = _ at e
  omega

/-- Read transfer for a kept frame field. -/
theorem rd_frame (keep : ∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q)
    (i c : ℕ) (lo : 1 ≤ i) (hi : i < 128) (hc : c < 64) (avoid : i ≠ 1 ∨ c < 24 ∨ 32 ≤ c) :
    Append.pointer t (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) =
      Append.pointer s (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) := by
  obtain ⟨b,ne⟩ := frame_kept i c lo hi hc avoid
  exact rd_congr (keep _ b ne)

/-- The same at offset zero. -/
theorem rd_frame0 (keep : ∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q)
    (i : ℕ) (lo : 1 ≤ i) (hi : i < 128) :
    Append.pointer t (BitVec.ofNat 64 (0x101000+64*i)) =
      Append.pointer s (BitVec.ofNat 64 (0x101000+64*i)) := by
  have e := rd_frame keep i 0 lo hi (by decide) (.inr (.inl (by decide)))
  simpa only [show BitVec.ofNat 64 0 = (0 : Word) from rfl,add_zero] using e

/-- A doubleword read of a kept, aligned frame field. -/
theorem mem_frame (keep : ∀ q : Word, 0x101000 ≤ q.toNat → q ≠ 0x101058 → t.getMem q = s.getMem q)
    (i c : ℕ) (lo : 1 ≤ i) (hi : i < 128) (hc : c < 64) (al : c % 8 = 0)
    (avoid : i ≠ 1 ∨ c < 24 ∨ 32 ≤ c) :
    t.getMem (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) =
      s.getMem (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) := by
  obtain ⟨b,ne⟩ := frame_kept i c lo hi hc avoid
  have same : alignToDword (BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (0x101000+64*i) + BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    rw [frame_align i c hi hc,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x101000+64*i < 2^64),Nat.mod_eq_of_lt (by omega : c < 2^64),
      Nat.mod_eq_of_lt (by omega : 0x101000+64*i+c < 2^64)]
    omega
  rw [same] at b ne
  exact keep _ b ne

#print axioms rd_congr
#print axioms frame_align
#print axioms frame_kept
#print axioms rd_frame
#print axioms rd_frame0
#print axioms mem_frame
end Alias29.U2752.LogHeads.Bucket.Site.S11
