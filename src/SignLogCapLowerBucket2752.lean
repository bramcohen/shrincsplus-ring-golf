import SignLogCapLowerStage2752
/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched codeBase)
open LowerFrames (seekPC)
open LogHeads (appendPC)
open TopHash (Space stored slot start parent)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open LogHeap (heads)
open LogHeap.Meter (head)
open LogHeads.Append (pointer bucket)
open WordMem
variable {l : Layer} {s t : MachineState} {m n j : Nat} {x y : Word} {a : BitVec 256}

theorem pending_label (l : Layer) (data : TopHash.Parsed s t a x y)
    (tab : HT3.Matched.Table t n m) (small : m ≤ 128) :
    ∃ i : Fin 128, (pending l t).getReg .x16 = BitVec.ofNat 64 i.val ∧
      pointer (pending l t) (slot t+24) = BitVec.ofNat 64 i.val ∧
      pointer (pending l t) (slot t+28) = 0 := by
  have bound := (Nat.mod_lt (a.toNat % 2^120) tab.fit.1).trans_le small
  let i : Fin 128 := ⟨_,bound⟩
  have eq : TopHash.residue (TopHash.modulus t) (t.getReg .x13) (t.getReg .x14) =
      BitVec.ofNat 64 i.val := by
    apply BitVec.eq_of_toNat_eq
    rw [tab.modEq,data.x13,data.x14,TopHash.residue_eq tab.fit,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i.val < 2^64 from by omega)]
  have read := TopSeek.word_eq_getWord32 tab.space.dest.align (pending l t)
  refine ⟨i,eq,?_,?_⟩
  · change pointer (pending l t) (slot t + BitVec.ofNat 64 24) = _
    rw [pointer,← read 24]
    change (extractWord32 ((pending l t).getMem (slot t+24)) 0).zeroExtend 64 = _
    rw [fields,if_pos rfl,(extractWord32_replaceWord32_other _ _).2,
      (extractWord32_replaceWord32_same _ _).1,eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  · change pointer (pending l t) (slot t + BitVec.ofNat 64 28) = 0
    rw [pointer,← read 28]
    change (extractWord32 ((pending l t).getMem (slot t+24)) 1).zeroExtend 64 = 0
    rw [fields,if_pos rfl,(extractWord32_replaceWord32_same _ _).2]
    rfl

theorem pending_bucket (l : Layer) (h : Space t) (i : Fin 128)
    (reg : (pending l t).getReg .x16 = BitVec.ofNat 64 i.val)
    (base : pointer t (t.getReg .x4 + 8) = heads l j) :
    bucket (pending l t) = head l j i := by
  have before := h.nodeBefore
  have small := h.dest.hi
  have size : MEMORY_BYTES < 2^64 := by decide
  have gap : (t.getReg .x4 + 8).toNat < (slot t).toNat := by
    rw [BitVec.toNat_add_of_lt (by change (t.getReg .x4).toNat + 8 < 2^64; omega)]
    change (t.getReg .x4).toNat + 8 < _
    omega
  have read := TopSeek.word_eq_getWord32 h.nodeFrame.align
  have keep : pointer (pending l t) (t.getReg .x4 + 8) = pointer t (t.getReg .x4 + 8) := by
    change pointer (pending l t) (t.getReg .x4 + BitVec.ofNat 64 8) = pointer t (t.getReg .x4 + BitVec.ofNat 64 8)
    rw [pointer,pointer,← read _ 8,← read _ 8,TopSeek.word,TopSeek.word,
      show alignToDword (BitVec.ofNat 64 8) = (8 : Word) from rfl,away l h _ (.inl gap)]
  rw [bucket,reg,show (pending l t).getReg .x4 = t.getReg .x4 from rfl,keep,base]
  rfl

#print axioms pending_label
#print axioms pending_bucket
end Alias29.U2752.OwnerMatched.Meter
