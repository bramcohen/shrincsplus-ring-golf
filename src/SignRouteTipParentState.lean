import SignRouteTipParentFrame

/-! The three live records and seek controls after the first match. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}

structure ParentRecord (l : Layer) (f : MachineState) (ans : BitVec 256) : Prop where
  start : first f (parentPtr l) = parentSlot l
  finish : (word f (parentPtr l) 4).toNat = (parentSlot l).toNat + 32
  step : word f (parentPtr l) 24 = 1
  cursor : word f (parentPtr l) 28 = headSlot l + 32
  lo : f.getMem (parentSlot l) = ans.extractLsb' 0 64
  hi : f.getMem (parentSlot l + 8) = TopHash.high ans
  left : extractWord32 (f.getMem (parentSlot l + 16)) 0 = (headSlot l).truncate 32
  right : extractWord32 (f.getMem (parentSlot l + 16)) 1 = (rightSlot l).truncate 32
  label : (extractWord32 (f.getMem (parentSlot l + 24)) 0).toNat =
    ans.toNat % 2^120 % parentMod l
  flag : extractWord32 (f.getMem (parentSlot l + 24)) 1 = 0

private theorem Returned.no_twin (out : Returned h l r u m w f) :
    w.getReg .x26 = m.getReg .x26 ∧
      extractWord32 (w.getMem (TopHash.slot m + 24)) 1 = 0 := by
  rcases out.inserted.twins with ⟨_,reg,flag⟩ | ⟨j,hj,_⟩
  · exact ⟨reg,flag⟩
  · omega

theorem Returned.record (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : ParentRecord l f (parentAnswer l h u (r.getReg .x11)) := by
  have ptr := (out.inserted.regs .x4 (by decide)).trans a.ordered.frame
  have slot : TopHash.slot m = parentSlot l := (a.empty d).dest
  have base : TopHash.start w = parentSlot l := out.inserted.startEq.trans (a.empty d).start
  have finish := out.inserted.endEq
  rw [slot,TopHash.slot,ptr] at finish
  rw [TopHash.start,ptr] at base
  have keep := out.draw.keep (parentPtr l) (by cases l <;> decide)
  obtain ⟨lo,upper,_⟩ := parent_span l
  have bound := (head_span l).2.1
  have gp : (grand l + 24).toNat < 0xc0000 := by cases l <;> decide
  have same (off : Word) (ho : off.toNat < 32) :
      f.getMem (parentSlot l + off) = w.getMem (parentSlot l + off) := by
    apply out.draw.keep
    intro eq
    rw [←eq,BitVec.toNat_add_of_lt (by omega)] at gp
    omega
  have saved := out.mem a d (parentPtr l + 24) (by unfold Away; cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)
    (.inl (lt_of_lt_of_le (by cases l <;> decide) lo))
  obtain ⟨ll,hh,left,right,label⟩ := out.inserted.record
  have flag := out.no_twin.2
  rw [slot] at ll hh left right label flag
  rw [a.ordered.left] at left
  rw [a.ordered.right] at right
  refine ⟨?_,?_,?_,?_,?_,(same _ (by decide)).trans hh,?_,?_,?_,?_⟩
  · rw [TopSeek.first,keep]; exact base
  · rw [word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero,keep]
    exact finish
  · rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,saved]; exact a.ordered.step
  · rw [word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,saved]; exact a.ordered.cursor
  · exact (out.draw.keep _ (by intro eq; rw [←eq] at gp; omega)).trans ll
  · rw [same _ (by decide)]; exact left
  · rw [same _ (by decide)]; exact right
  · rw [same _ (by decide)]; exact label
  · rw [same _ (by decide)]; exact flag

theorem Returned.controls (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) :
    f.getReg .x3 = 0xb2000 ∧ f.getReg .x6 = 0x92040 ∧ f.getReg .x26 = 0 ∧
      f.getReg .x28 = addr (LowerFrames.length l) := by
  have keep (j : Reg) (hs : j ∉ TopSeek.scratch) (hk : j ∉ [.x8,.x9,.x16,.x19])
      (hf : j ∉ TopHash.clobber) (eq : w.getReg j = m.getReg j) : f.getReg j = t.getReg j :=
    (out.draw.regs _ hs).trans (eq.trans ((a.ordered.regs _ hs).trans ((a.saved.regs _ hk).trans
      ((d.sibling.frame.regs _ hf).trans ((d.next.regs _ hs).trans (d.saved.regs _ hk))))))
  refine ⟨?_,?_,?_,?_⟩
  · exact (keep _ (by decide) (by decide) (by decide) (out.inserted.regs _ (by decide))).trans
      d.first.ctrl
  · exact (keep _ (by decide) (by decide) (by decide) (out.inserted.regs _ (by decide))).trans
      d.first.root
  · exact (keep _ (by decide) (by decide) (by decide) out.no_twin.1).trans d.first.twins
  · exact (keep _ (by decide) (by decide) (by decide) (out.inserted.regs _ (by decide))).trans
      d.first.last

theorem Returned.slots_eq (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : slots f = (LowerFrames.offers l).toNat :=
  (out.transfer a d).slots_eq.trans (a.slots_eq d)

theorem Returned.index (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : f.getMem 0x2008 = r.getReg .x11 :=
  out.receipt.tree.trans (a.index d)

theorem Returned.read (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (loaded : Loaded l h r u)
    {i : Nat} (hi : i < LowerLeaf.count l) : Readback l h r u f i :=
  loaded.read (out.available a d) hi

#print axioms Returned.record
#print axioms Returned.controls
#print axioms Returned.slots_eq
#print axioms Returned.index
#print axioms Returned.read
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
