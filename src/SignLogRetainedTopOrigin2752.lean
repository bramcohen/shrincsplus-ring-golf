import SignLogRetainedStatic2752

/-! See SignLogRetainedTopArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

def ChildrenAt (v s : MachineState) (x : Word) : Prop :=
  ∀ i, i < 2 → SlotEq v s (Signer.SaveTop.ptr (s.getMem (x+16)) i)

inductive TopOrigin (hash : Hash) (r s : MachineState) (j : Nat) (x : Word) : Prop
  | initial : j = 512 → x = 0x4bbb50 → SlotEq r s x → TopOrigin hash r s j x
  | tip {v u : MachineState} {m : Nat} :
      412 ≤ j → StaticCopy r v → v.getReg .x4 = frame j → TopHash.slot v = x →
      Fits m → TopHash.modulus v = divisor m →
      TopHash.Saved v u (hash (TopHash.packet (TopHash.tipWords v))) (TopHash.nonce v) 0 m →
      SlotEq u s x → TopOrigin hash r s j x
  | pair {v : MachineState} {m : Nat} :
      j < 412 → StaticCopy r v → v.getReg .x4 = frame j → TopHash.slot v = x →
      Fits m → TopHash.modulus v = divisor m → Paired v →
      (v.getReg .x17).toNat < 2^32 → (v.getReg .x18).toNat < 2^32 →
      HT3.Matched.Record v s (hash (TopHash.packet (TopHash.pairWords v))) m →
      ChildrenAt v s x → TopOrigin hash r s j x

def TopArchive (hash : Hash) (r s : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 824 → ∀ x, InList s j x → TopOrigin hash r s j x

structure SlotChange (hash : Hash) (r s t : MachineState) (j : Nat) : Prop where
  prior : ∀ x, InList s j x → SlotEq s t x
  casesAt : ∀ x, InList t j x → InList s j x ∨ TopOrigin hash r t j x

theorem SlotEq.ident (s : MachineState) (x : Word) : SlotEq s s x :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem TopArchive.advance (old : TopArchive hash r s) (inv : Inventory s)
    (step : ∀ j, 2 ≤ j → j < 824 → SlotChange hash r s t j) : TopArchive hash r t := by
  intro j lo hi x mem
  rcases (step j lo hi).casesAt x mem with prev|new
  · have keep := (step j lo hi).prior x prev
    cases old j lo hi x prev with
    | initial row place eq => exact .initial row place (eq.trans keep)
    | tip tip fixed ptr slot fit modEq saved eq =>
      exact .tip tip fixed ptr slot fit modEq saved (eq.trans keep)
    | @pair v m inner fixed ptr slot fit modEq paired left right record children =>
      have atSlot : SlotEq s t (TopHash.slot v) := by rw [slot]; exact keep
      refine .pair inner fixed ptr slot fit modEq paired left right (atSlot.record record) ?_
      intro i lt
      rw [keep.links]
      exact (children i lt).trans ((step (2*j+i) (by omega) (by omega)).prior _
        (inv.records j lo inner x prev i lt))
  · exact new

theorem startArchive {seed : BitVec 128} {ra sp : Word}
    (a : HT3.Launch.Loaded .sign hash seed ra sp r) : TopArchive hash r r := by
  intro j lo hi x mem
  obtain ⟨i,pos,room⟩ := mem
  have stop := (HT3.Launch.Layout.walkHeap a).finish j lo hi
  unfold HT3.Launch.Layout.initialCount at stop
  split at stop
  · subst j
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := a.trace
    have endEq : listEnd r 512 = 0x4bbb70 := par.finish
    refine .initial rfl (BitVec.eq_of_toNat_eq ?_) (.ident _ _)
    change x.toNat = 0x4bbb50
    omega
  · omega

theorem SlotEq.span (inv : Inventory s) (lo : 2 ≤ k) (hi : k < 824) (mem : InList s k x)
    (keep : ∀ q : Word, start k ≤ q.toNat → q.toNat%8 = 0 →
      q.toNat+8 ≤ start k+64*capacity k → t.getMem q = s.getMem q) :
    SlotEq s t x := by
  have al := (InList.source inv.lists lo hi mem).align
  obtain ⟨i,pos,room⟩ := mem
  have bound := inv.extent k lo hi
  rw [walkCapacity lo] at bound
  have first := inv.pool.first lo hi
  have upper := (allocation hi).2
  have off (z : Word) (a : z.toNat%8 = 0) (b : z.toNat ≤ 24) :
      t.getMem (x+z) = s.getMem (x+z) := by
    apply keep <;> rw [BitVec.toNat_add_of_lt (by omega)] <;> omega
  exact ⟨keep _ (by omega) al (by omega),off 8 (by decide) (by decide),
    off 16 (by decide) (by decide),by rw [off 24 (by decide) (by decide)]⟩

theorem apartRows {q : Word} (ne : k ≠ j) (l : start k ≤ q.toNat)
    (h : q.toNat+8 ≤ start k+64*capacity k) :
    q.toNat+8 ≤ start j ∨ start j+68*capacity j ≤ q.toNat := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have sep := mono (show k+1 ≤ j from lt)
    rw [start] at sep
    omega
  · have sep := mono (show j+1 ≤ k from gt)
    rw [start] at sep
    omega

theorem SlotChange.sameRow (inv : Inventory s) (lo : 2 ≤ k) (hi : k < 824)
    (base : t.getMem (frame k) = s.getMem (frame k))
    (keep : ∀ q : Word, start k ≤ q.toNat → q.toNat+8 ≤ start k+64*capacity k →
      t.getMem q = s.getMem q) : SlotChange hash r s t k := by
  refine ⟨fun _ mem => SlotEq.span inv lo hi mem (fun q low _ => keep q low),?_⟩
  intro x mem
  left
  simpa only [InList,listStart,listEnd,base] using mem

theorem SlotChange.other (inv : Inventory s) (outside : OutsideRow s t j)
    (hi : j < 824) (kl : 2 ≤ k) (kh : k < 824) (ne : k ≠ j) : SlotChange hash r s t k := by
  have low := (allocation hi).1
  have low' := (allocation kh).1
  apply SlotChange.sameRow inv kl kh
  · apply outside <;> rw [frame_nat (by omega)] <;> (try unfold node) <;> omega
  · intro q l h
    exact outside q (by omega) (by unfold node; omega) (apartRows ne l h)

#print axioms SlotEq.ident
#print axioms TopArchive.advance
#print axioms startArchive
#print axioms SlotEq.span
#print axioms apartRows
#print axioms SlotChange.sameRow
#print axioms SlotChange.other
end Alias29.U2752.SignerLog.HT3Walk
end
