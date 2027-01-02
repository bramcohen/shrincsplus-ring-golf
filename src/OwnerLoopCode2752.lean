import OwnerLoopSites2752
import OwnerMatched2752
import OwnerBatchSkipCode2752
import HT3LoopRefresh2752

/-! The six callback combiners have identical code and share the
HT3 live cursor, frame and output-list representation. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}

/-- The common frame excludes the HASH buffers. Also retain the
tree word inside those buffers for the next packet. -/
structure Kept (g : HT3.Loop.Layout) (s t : MachineState) : Prop where
  frame : Keep g s t
  tree : t.getMem 0x2008 = s.getMem 0x2008

theorem Kept.trans (a : Kept g s t) (d : Kept g t u) : Kept g s u :=
  ⟨a.frame.trans d.frame,d.tree.trans a.tree⟩

private theorem halves (a b : Word) (lo : extractWord32 a 0 = extractWord32 b 0)
    (hi : extractWord32 a 1 = extractWord32 b 1) : a = b := by
  have l := congrArg BitVec.toNat lo
  have h := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at l h
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  omega

theorem tree (lo : read t 0x2008 = read s 0x2008) (hi : read t 0x200c = read s 0x200c) :
    t.getMem 0x2008 = s.getMem 0x2008 :=
  halves _ _ (BitVec.eq_of_toNat_eq lo) (BitVec.eq_of_toNat_eq hi)

theorem keep (h : Bounds g p m) (a : TopBatch.Next.Frame g s t) : Kept g s t := by
  obtain ⟨lo,_,up⟩ := h.parent
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  exact ⟨ordinary a,tree (a _ ⟨by decide,by decide⟩ (by omega) (by omega))
    (a _ ⟨by decide,by decide⟩ (by omega) (by omega))⟩

open TopHash

theorem beyond (h : HT3.Matched.Table s n m)
    {a : BitVec 256} (ins : OwnerMatched.Inserted b r s t a n m)
    (q : Word) (pkt : q.toNat < 0x2000 ∨ 0x2060 ≤ q.toNat) (row : q ≠ s.getReg .x4)
    (away : q.toNat < (start s).toNat ∨ (slot s).toNat+32 ≤ q.toNat) :
    t.getMem q = s.getMem q := by
  have count := h.count
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  apply ins.mem q pkt row (by omega)
  intro j hj eq
  have pos := h.old hj
  have d : (24 : Word).toNat = 24 := rfl
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at away
  omega

theorem cursors (h : HT3.Matched.Table s n m)
    {a : BitVec 256} (out : OwnerMatched.Inserted b r s t a n m) :
    TopCombine.used t = TopCombine.used s ∧ TopCombine.stop t = TopCombine.stop s := by
  have al := h.space.nodeFrame.align
  have frame := out.regs .x4 (by decide)
  have field (d : Word) (lo : 0 < d.toNat) (hi : d.toNat < 64) :
      t.getMem (s.getReg .x4+d) = s.getMem (s.getReg .x4+d) := by
    have upper := h.space.dest.hi
    have count := h.count
    have before := h.before
    have lower := h.space.nodeFrame.lo
    have small : MEMORY_BYTES < 2^64 := by decide
    have addr : (s.getReg .x4+d).toNat = (s.getReg .x4).toNat+d.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    exact beyond h out _ (by omega) (by intro eq; rw [eq] at addr; omega) (by omega)
  constructor
  · rw [TopCombine.used,TopCombine.used,frame]
    change (t.getWord32 (s.getReg .x4 + BitVec.ofNat 64 52)).zeroExtend 64 =
      (s.getWord32 (s.getReg .x4 + BitVec.ofNat 64 52)).zeroExtend 64
    rw [← TopSeek.word_eq_getWord32 al,← TopSeek.word_eq_getWord32 al,
      TopSeek.word,TopSeek.word,field _ (by decide) (by decide)]
  · rw [TopCombine.stop,TopCombine.stop,frame]
    change (t.getWord32 (s.getReg .x4 + BitVec.ofNat 64 56)).zeroExtend 64 =
      (s.getWord32 (s.getReg .x4 + BitVec.ofNat 64 56)).zeroExtend 64
    rw [← TopSeek.word_eq_getWord32 al,← TopSeek.word_eq_getWord32 al,
      TopSeek.word,TopSeek.word,field _ (by decide) (by decide)]

end Alias29.U2752.OwnerLoop
