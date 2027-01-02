import HT3FinalKeygen2752
import HT3FrameRead2752

/-! Specialize the final transition to the installed addresses.
Only the five static fields below need to survive unchanged between
initialization and full. The dynamic right cursor is read at full. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read small)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000

variable {init before s : MachineState} {g : Loop.Layout} {m n : Nat} {ra : Word}

structure Installed (before s : MachineState) (ra : Word) (n : Nat) : Prop where
  frame : s.getReg .x4 = 0x92080
  root : s.getReg .x6 = 0x92040
  link : TopCall.Saved s ra
  staticFields : ∀ z ∈ [0x92050,0x92080,0x920b0,0x920b8,0x920f0], read s z = read before z
  used : read s 0x920f4 = 0x1ae7f8+4*n
  right : ListData s 0x1ae7f8 n

theorem installed (heap : Frames.Heap 823 init before)
    (fields : Installed before s ra n) (h : Loop.Input g 0x92040 m s) :
    Context s g ra 0x1ae7f8 n ∧ g.cap = 7183 := by
  have root := heap.readback 1 (by decide) (by decide)
  have left := heap.readback 2 (by decide) (by decide)
  have right := heap.readback 3 (by decide) (by decide)
  have frame : g.f = 0x92080 := by
    have eq := congrArg BitVec.toNat (h.frame.symm.trans fields.frame)
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    rw [small (by omega)] at eq
    exact eq
  have atRoot : read s 0x92050 = 0x92080 :=
    (fields.staticFields _ (by decide)).trans (congrArg BitVec.toNat root.left)
  have atStart : read s 0x92080 = 0xc0000 :=
    (fields.staticFields _ (by decide)).trans (congrArg BitVec.toNat left.start)
  have atOut : read s 0x920b0 = 0x1303c0 :=
    (fields.staticFields _ (by decide)).trans (congrArg BitVec.toNat left.out)
  have atStop : read s 0x920b8 = 0x1373fc :=
    (fields.staticFields _ (by decide)).trans (congrArg BitVec.toNat left.stop)
  have atRight : read s 0x920f0 = 0x1ae7f8 :=
    (fields.staticFields _ (by decide)).trans (congrArg BitVec.toNat right.out)
  have a := h.start
  have d := h.out
  have lim := h.stop
  rw [frame] at a d lim
  have start := a.symm.trans atStart
  have out := d.symm.trans atOut
  have stop := lim.symm.trans atStop
  exact ⟨⟨frame,start.ge,fields.root,fields.link,atRoot,atRight,fields.used,by omega,fields.right⟩,
    by omega⟩

/-- From full at frame 2 through the final public key, with the image's
capacity derived from the installed addresses. This includes all three
one-block root calls and covers execution truncated at any fuel. -/
theorem keygen_bound (heap : Frames.Heap 823 init before)
    (fields : Installed before s 0x1020 n) (pc : s.pc = 0x15f8)
    (h : Loop.Input g 0x92040 m s) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤ 7186 := by
  obtain ⟨ctx,cap⟩ := installed heap fields h
  exact (compressions pc h ctx hash fuel).trans (by omega)

#print axioms installed
#print axioms keygen_bound
end Alias29.U2752.HT3.Last
