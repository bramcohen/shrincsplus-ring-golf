import SignOwnerRootCaller

/-! Reverse heap order at the two children of the owner root. The
right output comes from the actual execution history. If the left
prefix is full already, the next four instructions enter its batch. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items Valid w read small survivors word_read)
open TopSeek (loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {h : Tree} {l g : HT3.Loop.Layout} {q : Hash}
  {ys : Items} {blocks cycles : Nat}

/-- Right child at full. The root link is checked in the incoming memory. -/
structure RightChild (h : Tree) (g : HT3.Loop.Layout) (s : MachineState) : Prop where
  pc : s.pc = loc h.seek (90+60)
  input : HT3.Loop.Input g 0x101040 128 s
  node : g.f = 0x1010c0
  root : s.getReg .x6 = 0x101040
  child : read s (0x101040+16) = 0x101080
  low : 0x104000 ≤ g.a
  high : g.d ≤ 0x800000

structure LeftSeek (h : Tree) (g : HT3.Loop.Layout) (s : MachineState) (r : Nat) : Prop where
  pc : s.pc = h.seek
  frame : s.getReg .x4 = 0x101080
  mode : s.getReg .x7 = 1
  root : s.getReg .x6 = 0x101040
  child : read s (0x101040+16) = 0x101080
  beginEq : first s = w g.d
  right : Suffix s (first s) (limit s) r

theorem RightChild.exit (a : RightChild h g s)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys blocks cycles) :
    LeftSeek h g t (survivors ys).length := by
  have f := a.node
  have lo := a.low
  have root := (out.regs .x6 (by decide)).trans a.root
  have diff : w (g.f-64) ≠ t.getReg .x6 := by rw [root,f]; decide
  have start : first t = w g.d := by
    change TopCombine.read t (w (0x1010c0+48)) = _
    rw [word_read,← f,out.unchanged _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
      (by omega) (.inl (by omega)),a.input.out]
  refine ⟨out.pc.trans (if_neg diff),out.cursor.trans (by rw [f]; rfl),
    out.mode.trans (if_neg diff),root,?_,start,?_⟩
  · exact (out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
      (by omega) (.inl (by omega))).trans a.child
  · rw [start]
    change Suffix t (w g.d) (TopCombine.read t (w (0x1010c0+52))) _
    rw [word_read,← f,out.used]
    exact produced out a.input.aligned.2 a.low a.high

theorem right_child (a : RightChild h g s) (hash : Hash) :
    ∃ t ys blocks cycles, Run hash s t blocks ∧
      OwnerLoop.Batch hash h.seek 90 g 0x101040 128 s t ys blocks cycles ∧
      LeftSeek h g t (survivors ys).length := by
  obtain ⟨v,xs,b,c,run,out⟩ := OwnerLoop.full hash (Callback.batch_site h) a.pc a.input
  exact ⟨v,xs,b,c,run.replay (R := Run hash) Run.steps Run.hash Run.trans,out,a.exit out⟩

/-- Both child inputs refer to the state before running the right child.
The left frame is described with the cursor parked on it. -/
structure Siblings (h : Tree) (l g : HT3.Loop.Layout) (s : MachineState) : Prop
    extends RightChild h g s where
  left : HT3.Loop.Input l 0x101040 128 (s.setReg .x4 0x101080)
  leftFrame : l.f = 0x101080
  leftKids : l.kids = 0x101100
  leftLow : 0x104000 ≤ l.a
  separate : l.d+4*l.cap ≤ g.a
  leftFirst : g.d+4*g.cap ≤ l.l
  leftSecond : g.d+4*g.cap ≤ l.q
  saturated : read s (0x101080+8) = l.a+32*l.r

private theorem Siblings.next (a : Siblings h l g s)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys blocks cycles) :
    ∃ u, Steps image t 4 4 u ∧ TopSeek.Kept t u ∧ u.pc = loc h.seek (90+60) ∧
      u.getReg .x4 = 0x101080 := by
  have x := a.toRightChild.exit out
  have f := a.node
  have lo := a.low
  have root : TopSeek.root t = false := by rw [TopSeek.root,x.frame,x.root]; decide
  have e : read s (0x101080+4) = l.a+32*l.r := by
    rw [← a.leftFrame]
    exact a.left.endEq
  have full : TopSeek.full t = true := by
    unfold TopSeek.full TopSeek.field
    rw [x.frame]
    change (!(TopCombine.read t (w (0x101080+4))).ult
      (TopCombine.read t (w (0x101080+8)))) = true
    rw [word_read,word_read,
      out.unchanged _ ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
        (by omega) (.inl (by omega)),
      out.unchanged (0x101080+8) ⟨by decide,by decide⟩ (by decide) (by omega) (by omega)
        (by omega) (.inl (by omega)),e,a.saturated]
    simp [BitVec.ult]
  have site : OwnerSeek.Site h.seek := by
    cases h with
    | four => exact .four
    | five => exact .five
    | six => exact .six
  obtain ⟨v,st,pc,fr,keep⟩ := site.seek x.pc (by rw [x.frame]; unfold TopSeek.Span; decide)
  simp only [TopSeek.seekCost,OwnerSeek.seekPC,root,full,Bool.false_eq_true,if_false,if_true]
    at st pc
  exact ⟨v,st,keep,pc,fr.trans x.frame⟩

theorem Siblings.last (a : Siblings h l g s)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys blocks cycles) :
    ∃ u, Steps image t 4 4 u ∧ Last h l 0x101040 128 (survivors ys).length u := by
  obtain ⟨v,st,keep,pc,cursor⟩ := a.next out
  have x := a.toRightChild.exit out
  have f := a.node
  have lo := a.low
  have lf := a.leftFrame
  have lk := a.leftKids
  have root := (keep.regs .x6 (by decide)).trans x.root
  have col : first v = first t := by
    unfold first TopCombine.read MachineState.getWord32 MachineState.getMem
    rw [keep.mem]
  have old (z : Nat) (al : z%4 = 0) (bounds : 0x101040 ≤ z)
      (good : z < 0x1010c0 ∨ (0x101100 ≤ z ∧ z < 0x101180)) :
      read v z = read (s.setReg .x4 0x101080) z :=
    (TopBatch.read_congr keep.mem z).trans (out.unchanged _ ⟨al,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (.inl (by omega)))
  have sep := a.separate
  have hi := a.high
  have slots := g.slots.2
  have later : l.d+4*l.cap ≤ (first v).toNat := by
    rw [col,x.beginEq,small (by omega)]
    omega
  refine ⟨v,st,pc,?_,lf,root,(TopBatch.read_congr keep.mem _).trans x.child,
    a.leftLow,by omega,later,cols_copy x.right ?_⟩
  · have z := a.left
    have ports := z.ports
    have moved (reg : Reg) (m : reg ∉ TopSeek.scratch)
        (n : reg ∉ TopCombine.scratch ++ HT3.Loop.changed) :=
      (keep.regs reg m).trans (out.regs reg n)
    refine ⟨z.toBounds,cursor.trans (by rw [lf]; rfl),
      by rw [cursor,root]; decide,by rw [keep.regs .x7 (by decide),x.mode]; decide,
      ⟨(moved .x5 (by decide) (by decide)).trans ports.mode,
        (moved .x10 (by decide) (by decide)).trans ports.src,
        (moved .x11 (by decide) (by decide)).trans ports.bytes,
        (moved .x12 (by decide) (by decide)).trans ports.dst,
        (keep.regs .x27 (by decide)).trans out.radix⟩,z.capacity,
      (old _ (by omega) (by omega) (by omega)).trans z.start,
      (old _ (by omega) (by omega) (by omega)).trans z.endEq,
      (old _ (by omega) (by omega) (by omega)).trans z.kids,
      (old _ (by omega) (by omega) (by omega)).trans z.parentEq,
      (old _ (by omega) (by omega) (by omega)).trans z.modulus,
      (old _ (by omega) (by omega) (by omega)).trans z.out,
      (old _ (by omega) (by omega) (by omega)).trans z.empty,
      (old _ (by omega) (by omega) (by omega)).trans z.stop,
      (old _ (by omega) (by omega) (by omega)).trans z.leftStart,
      (old _ (by omega) (by omega) (by omega)).trans z.leftEnd,
      (old _ (by omega) (by omega) (by omega)).trans z.rightStart,
      (old _ (by omega) (by omega) (by omega)).trans z.rightEnd,?_,?_⟩
    · intro i lt
      have := a.leftFirst
      obtain ⟨al,_,lim⟩ := l.left
      unfold TopBatch.Next.Layout.row
      rw [TopBatch.read_congr keep.mem,out.unchanged _ ⟨by omega,by omega⟩
        (by omega) (by omega) (by omega) (by omega) (.inr (by omega))]
      exact z.left i lt
    · intro i lt
      have := a.leftSecond
      obtain ⟨al,_,lim⟩ := l.right
      unfold TopBatch.Next.Layout.col
      rw [TopBatch.read_congr keep.mem,out.unchanged _ ⟨by omega,by omega⟩
        (by omega) (by omega) (by omega) (by omega) (.inr (by omega))]
      exact z.right i lt
  · intro z _
    unfold TopCombine.read MachineState.getWord32 MachineState.getMem
    rw [keep.mem]

/-- Execute both sibling batches through the start of the root scan. -/
theorem siblings (a : Siblings h l g s) (hash : Hash) :
    ∃ u b, Run hash s u b ∧ b ≤ g.cap+l.cap ∧ Ready h u := by
  obtain ⟨t,_,_,_,pre,out,_⟩ := right_child a.toRightChild hash
  obtain ⟨v,st,w⟩ := a.last out
  obtain ⟨u,_,_,_,tail,done,_,r⟩ := ready w hash
  exact ⟨u,_,(pre.trans (.steps st)).trans tail,by
    have := out.count
    have := done.count
    omega,r⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
