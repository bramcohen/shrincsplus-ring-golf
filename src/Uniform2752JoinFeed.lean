import Uniform2752JoinPre

/-! The output pointers from both children are safe 32-byte inputs
to right_out. The actual START and END are the low and high halves
of the producer's first word. -/

namespace Alias29.U2752.JoinNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open TopBatch.Next (Layout)
open TopBatch (read w small)
open JoinPick (Control)
open JoinRecover (Child)
open JoinAction (Located slots values ChildOutput)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

local instance inputAddrEq : DecidableEq Body := Classical.typeDecidableEq _

variable {s : MachineState} {g : TopBatch.Next.Layout} {d k p i m : Nat} {head tree : Word} {l r c : Child}

private theorem index {X : Type} [DecidableEq X] (A B : List X) (a : Nat) (x : X)
    (hx : x ∈ B) : ∃ i < (cells A B).length, a+32*(cells A B).idxOf x = a+32*i :=
  ⟨_,List.idxOf_lt_length_iff.mpr (mem_cells.mpr (List.mem_append_right _ hx)),rfl⟩

theorem pointer (out : ChildOutput s d c m) (whereAt : Located g c)
    (low : 0x2060 ≤ c.start) (al : c.start%8 = 0) (hi : i < (values c).length) :
    TopHash.Span (w (read s (d+4*i))) 32 := by
  obtain ⟨⟨x,hx,_,ptr⟩,_⟩ := out.array i hi
  obtain ⟨j,lt,eq⟩ := index c.first c.batch c.start x hx
  have bound : c.start+32*(cells c.first c.batch).length ≤ 2^24 := whereAt.2.2
  have addr : c.ref x = c.start+32*j := eq
  rw [ptr,addr]
  have pos : (w (c.start+32*j)).toNat = c.start+32*j := small (by omega)
  exact ⟨by omega,by rw [pos];change c.start+32*j+32 ≤ 2^24;omega,by omega⟩

theorem Pre.input (h : Pre g p k s) (ctl : Control s g.a g.cap k head tree)
    (count : (TopHash.slot s).toNat = g.a+32*g.r)
    (left : Produced s g.l m l) (right : Produced s g.q m r)
    (lo : Located g l) (hi : Located g r)
    (al : l.start%8 = 0) (ar : r.start%8 = 0)
    (rows : g.m = (values l).length) (cols : g.n = (values r).length) :
    HT3.Loop.Input g p k s := by
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  have eq : (s.getReg .x4).toNat = g.f := by rw [h.frame,small (by omega)]
  have base : read s g.f = g.a := by
    rw [← eq,JoinBand.low s _ ctl.frame.align]
    have val := congrArg BitVec.toNat ctl.startEq
    rw [TopHash.start,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      small (by omega)] at val
    exact val
  have stop : read s (g.f+4) = g.a+32*g.r := by
    rw [← eq,JoinBand.high s _ ctl.frame.align]
    rw [TopHash.slot,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at count
    exact count
  refine ⟨h.toBounds,h.frame,ctl.ne,by rw [ctl.mode];decide,ctl.ports,h.capacity,base,stop,
    h.kids,h.parentEq,h.modulus,h.out,h.empty,h.stop,h.leftStart,h.leftEnd,h.rightStart,h.rightEnd,
    ?_,?_⟩
  · intro i lt
    have := lo.2.1
    exact pointer left.output lo (by omega) al (rows ▸ lt)
  · intro j lt
    have := hi.2.1
    exact pointer right.output hi (by omega) ar (cols ▸ lt)

#print axioms Pre.input
end
end Alias29.U2752.JoinNode
