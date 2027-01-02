import HT3FinalLists2752

/-! Frame 2 is the last internal node processed before root combine.
The right output and saved link survive the left batch. The left
output and its exact length are computed by that batch. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w survivors prepared)
open TopCombine (loc)
open Loop (Layout)
set_option maxRecDepth 7500
set_option maxHeartbeats 1500000

variable {im : Image} {b ra : Word} {s t : MachineState} {g : Loop.Layout}
variable {m n d : Nat} {ys : Items} {c : ExecCost}

structure Context (s : MachineState) (g : Loop.Layout) (ra : Word) (d n : Nat) : Prop where
  last : g.f = 0x92080
  heap : 0xc0000 ≤ g.a
  root : s.getReg .x6 = 0x92040
  link : TopCall.Saved s ra
  left : read s 0x92050 = 0x92080
  out : read s 0x920f0 = d
  used : read s 0x920f4 = d+4*n
  after : g.d+4*g.cap ≤ d
  right : ListData s d n

private theorem combine (x y : Word)
    (lo : (extractWord32 x 0).toNat = (extractWord32 y 0).toNat)
    (hi : (extractWord32 x 1).toNat = (extractWord32 y 1).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

theorem Context.link_after (w : Context s g ra d n)
    (out : Loop.Batch im b g 0x92040 m s t ys c) : TopCall.Saved t ra := by
  have := w.heap
  have := w.last
  refine ⟨(out.regs _ (by decide)).trans w.link.ctrl,Eq.trans ?_ w.link.link⟩
  apply combine
  · exact out.unchanged 0xb2000 (by unfold TopBatch.Valid; decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  · exact out.unchanged 0xb2004 (by unfold TopBatch.Valid; decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)

theorem Context.right_after (w : Context s g ra d n)
    (out : Loop.Batch im b g 0x92040 m s t ys c) : ListData t d n := by
  obtain ⟨al,limit,slots⟩ := w.right
  have := w.last
  have := w.heap
  have := w.after
  have := g.slots.2
  refine ⟨al,limit,fun i lt => ?_⟩
  rw [out.unchanged (d+4*i) ⟨by omega,by omega⟩ (by omega)
    (by omega) (by omega) (by omega) (by omega)]
  exact slots i lt

structure Ready (s : MachineState) (b ra : Word) (l r : Nat) : Prop
    extends Root.Ready s b ra l r where
  aligned : ∀ i j, TopCombine.First (prepared s) l r i j → Root.Aligned s i j

private theorem range (pc : t.pc = loc b 318)
    (x4 : t.getReg .x4 = 0x92040) (x6 : t.getReg .x6 = 0x92040)
    (saved : TopCall.Saved t ra) (kids : read t 0x92050 = 0x92080)
    (l : read t 0x920b0 = g.d) (le : read t 0x920b4 = g.d+4*m)
    (r : read t 0x920f0 = d) (re : read t 0x920f4 = d+4*n)
    (left : ListData t g.d m) (right : ListData t d n) : Ready t b ra m n := by
  have child : TopCombine.child t = 0x92080 := by
    rw [TopCombine.child,x4]
    exact (TopBatch.word_read t 0x92050).trans (congrArg TopBatch.w kids)
  have x28 : (prepared t).getReg .x28 = 0x92080 := child
  have x29 : (prepared t).getReg .x29 = w g.d := by
    change TopCombine.read t (TopCombine.child t + 48) = _
    rw [child]
    exact (TopBatch.word_read t 0x920b0).trans (congrArg TopBatch.w l)
  have x30 : (prepared t).getReg .x30 = w (g.d+4*m) := by
    change TopCombine.read t (TopCombine.child t + 52) = _
    rw [child]
    exact (TopBatch.word_read t 0x920b4).trans (congrArg TopBatch.w le)
  have rs : TopCombine.rightStart (prepared t) = w d := by
    rw [TopCombine.rightStart,x28]
    exact (TopBatch.word_read t 0x920f0).trans (congrArg TopBatch.w r)
  have endEq : TopCombine.rightEnd (prepared t) = w (d+4*n) := by
    rw [TopCombine.rightEnd,x28]
    exact (TopBatch.word_read t 0x920f4).trans (congrArg TopBatch.w re)
  have ldata : ListData (prepared t) g.d m := ⟨left.align,left.bound,left.slots⟩
  have rdata : ListData (prepared t) d n := ⟨right.align,right.bound,right.slots⟩
  refine ⟨⟨pc,x4.trans x6.symm,⟨by rw [x4]; unfold TopCombine.span; decide,⟨by rw [x28]; unfold TopCombine.span; decide,?_,?_⟩⟩,saved⟩,?_⟩
  · rw [x29,x30]
    exact ldata.range.1
  · rw [rs,endEq]
    exact rdata.range.1
  · intro i j first
    rw [Root.Aligned,Root.left,Root.right,TopCombine.lp,TopCombine.rp,x29,rs]
    exact ⟨ldata.range.2 i first.left,rdata.range.2 j first.right⟩

theorem ready (input : Loop.Input g 0x92040 m s) (ctx : Context s g ra d n)
    (out : Loop.Batch im b g 0x92040 m s t ys c) :
    Ready t b ra (survivors ys).length n := by
  have lo := ctx.heap
  have addr := ctx.last
  have x6 := (out.regs .x6 (by decide)).trans ctx.root
  have x4 := out.cursor
  have pc := out.pc
  rw [addr] at x4
  rw [addr,x6,if_pos (by decide)] at pc
  have used := out.used
  rw [addr] at used
  refine range (g := g) pc x4 x6 (ctx.link_after out) ?_ ?_ used ?_ ?_
    (child out input.aligned.2).1 (ctx.right_after out)
  · exact (out.unchanged _ (by unfold TopBatch.Valid; decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.left
  · have left := input.out
    rw [addr] at left
    exact (out.unchanged _ (by unfold TopBatch.Valid; decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans left
  · exact (out.unchanged _ (by unfold TopBatch.Valid; decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.out
  · exact (out.unchanged _ (by unfold TopBatch.Valid; decide) (by decide) (by omega) (by omega)
      (by omega) (by omega)).trans ctx.used

#print axioms Context.link_after
#print axioms ready
end Alias29.U2752.HT3.Last
