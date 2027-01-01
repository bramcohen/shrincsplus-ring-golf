import SignLowerListBound
import SignRouteTipSaved
import TopSeekZero

/-! Store the first left record of a lower tip pair and return it
to a parent at STEP zero. The partner range is empty. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr lists seekPC leafIndex)
open TopSeek (word Kept AfterZero)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b c d e q : MachineState}
  {h : Hash} {a : BitVec 256}

structure Siblings (l : Layer) (j : Nat) : Prop where
  tips : LowerFrames.count l / 2 ≤ 2*j
  hi : 2*j+1 < LowerFrames.count l

theorem Siblings.lo (pair : Siblings l j) : 2 ≤ j := by
  have := pair.tips
  have : 512 ≤ LowerFrames.count l / 2 := by cases l <;> decide
  omega

theorem Siblings.left (pair : Siblings l j) : 2*j < LowerFrames.count l :=
  Nat.lt_of_succ_lt pair.hi

theorem Siblings.inner (pair : Siblings l j) : j < LowerFrames.count l / 2 := by
  have := pair.hi
  omega

theorem Siblings.parent (pair : Siblings l j) : j < LowerFrames.count l := by
  have := pair.hi
  omega

structure Crossed (l : Layer) (j : Nat) (a : BitVec 256) (b c d : MachineState) : Prop where
  pair : Siblings l j
  saved : SavedAt l (addr (2*j)) (lists l (2*j)) a b c
  pc : d.pc = seekPC l
  draw : AfterZero (addr j) c d

theorem Siblings.cross (pair : Siblings l j)
    (empty : Vacant l (addr (2*j)) (lists l (2*j)) a b)
    (parent : TopHash.parent b = addr j) (step : word b (addr j) 24 = 0) :
    ∃ c d k, Steps image b k (k+15) d ∧ k ≤ 44 ∧ Crossed l j a b c d := by
  obtain ⟨c,k,store,bound,saved⟩ := empty.save
  have ptr := (saved.regs .x4 (by decide)).trans empty.ptr
  have mode := (saved.regs .x7 (by decide)).trans empty.batch
  have size := pair.hi.trans_le (LowerFrames.count_le l)
  have p := LowerFrames.addr_nat (j := j) (by omega)
  have left := LowerFrames.addr_nat (j := 2*j) (by omega)
  unfold LowerFrames.base at p left
  have lo := (LowerFrames.list_span pair.left.le).1
  have keep (q : Word) (ne : q ≠ addr (2*j)) (hi : q.toNat < 0xc0000) :=
    saved.mem q ne (.inl (lt_of_lt_of_le hi lo))
  have link : TopSeek.field c 20 = addr j := by
    have added : (addr (2*j) + 16).toNat = (addr (2*j)).toNat + 16 := by
      rw [BitVec.toNat_add_of_lt (by change (addr (2*j)).toNat + 16 < 2^64; omega)]
      rfl
    rw [TopSeek.field,ptr,word,show alignToDword (BitVec.ofNat 64 20) = 16 from rfl,
      keep _ (by intro eq; rw [eq] at added; omega) (by omega)]
    rw [TopHash.parent,empty.ptr] at parent
    exact parent
  have count : word c (addr j) 24 = 0 := by
    have added : (addr j + 24).toNat = (addr j).toNat + 24 := by
      rw [BitVec.toNat_add_of_lt (by change (addr j).toNat + 24 < 2^64; omega)]
      rfl
    have := pair.lo
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,keep _ (by intro eq; rw [eq] at added; omega) (by omega)]
    exact step
  have record : word c (c.getReg .x4) 0 = lists l (2*j) := by
    rw [word,ptr,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
    exact saved.start
  have span : TopSeek.Span (word c (c.getReg .x4) 0) 32 := by
    rw [record]
    exact ⟨(LowerFrames.list_span pair.left.le).2.2,empty.dest ▸ empty.space.dest.hi⟩
  obtain ⟨d,run,pc,draw⟩ := (LowerFrames.site l).shared.zero_draw saved.pc mode link count
    (by rw [ptr]; exact LowerFrames.frame_span pair.left)
    (LowerFrames.frame_span pair.parent)
    (by rw [ptr,(LowerFrames.adjacent pair.hi).1]; exact LowerFrames.frame_span pair.hi) span
  exact ⟨c,d,k+21,by rw [show k+21+15 = k+15+21 by omega]; exact store.trans run,
    by omega,pair,saved,pc,draw⟩

theorem Crossed.keep (cr : Crossed l j a b c d) (q : Word)
    (left : q ≠ addr (2*j)) (parent : q ≠ addr j + 24)
    (gap : q.toNat < (lists l (2*j)).toNat ∨ (lists l (2*j)).toNat + 32 ≤ q.toNat) :
    d.getMem q = b.getMem q :=
  (cr.draw.keep _ parent).trans (cr.saved.mem _ left gap)

theorem Crossed.fixed (cr : Crossed l j a b c d) (q : Word)
    (safe : q.toNat < 0x92000 ∨ (0xb2000 ≤ q.toNat ∧ q.toNat < 0xc0000) ∨
      0x800000 ≤ q.toNat) : d.getMem q = b.getMem q := by
  have lo := (LowerFrames.list_span cr.pair.left.le).1
  have room := LowerFrames.first_record (j := 2*j) (by have := cr.pair.lo; omega) cr.pair.left
  have size := cr.pair.hi.trans_le (LowerFrames.count_le l)
  have p := LowerFrames.addr_nat (j := j) (by omega)
  have left := LowerFrames.addr_nat (j := 2*j) (by omega)
  unfold LowerFrames.base at p left
  have added : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by change (addr j).toNat + 24 < 2^64; omega)]
    rfl
  exact cr.keep q (by rintro rfl; omega) (by rintro rfl; omega) (by omega)

theorem Crossed.transfer (cr : Crossed l j a b c d) : Transfer b d := by
  refine ⟨(cr.draw.regs _ (by decide)).trans (cr.saved.regs _ (by decide)),
    cr.fixed _ (by decide),cr.fixed _ (by decide),?_⟩
  intro p hp
  unfold Safe at hp
  exact cr.fixed _ (by omega)

#print axioms Siblings.cross
#print axioms Crossed.fixed
#print axioms Crossed.transfer
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
