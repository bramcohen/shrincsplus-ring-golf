import Uniform2752JoinDescend

/-! Child addresses and completed lengths at seek. This information
depends on the saved step and memory, before x8 and x9 are loaded. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinBounds (draws others count)
open JoinLoop (fieldNat)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

structure Geometry (s : MachineState) (x y : Word) (nx ny a : Nat) : Prop where
  draw : Span x 64
  partner : Span y 64
  dsize : (TopSeek.first s x).toNat+32*draws nx ny a ≤ 2^24
  psize : (TopSeek.first s y).toNat+32*others nx ny a ≤ 2^24
  da : (TopSeek.first s x).toNat%8 = 0
  pa : (TopSeek.first s y).toNat%8 = 0
  small : a < 2^32
  lazyReady : batch s = false → a/2 < draws nx ny a ∧ count a ≤ others nx ny a
  complete : batch s = true →
    (word s x 44).toNat = (TopSeek.first s x).toNat+32*draws nx ny a ∧
    (word s y 44).toNat = (TopSeek.first s y).toNat+32*others nx ny a

variable {s t v : MachineState} {x y : Word} {nx ny a : Nat}

theorem Geometry.fields (h : Geometry s x y nx ny a) (keep : Kept s t)
    (dx : t.getReg .x9 = x) (py : t.getReg .x8 = y) (step : (t.getReg .x13).toNat = a)
    (bit : t.getReg .x14 = side (t.getReg .x13)) :
    JoinRange.Fields t nx ny a := by
  have parity : (t.getReg .x14).toNat = a%2 := by
    rw [bit,side,BitVec.toNat_and,step]
    exact Nat.and_one_is_mod a
  have mode : batch t = batch s := by rw [batch,batch,keep.regs .x7 (by decide)]
  have d : startAt t .x9 = TopSeek.first s x := by
    simp only [startAt,dx,TopSeek.first,MachineState.getMem,keep.mem]
  have p : startAt t .x8 = TopSeek.first s y := by
    simp only [startAt,py,TopSeek.first,MachineState.getMem,keep.mem]
  refine ⟨step,parity,h.small,by rw [d];exact h.dsize,by rw [p];exact h.psize,
    by rw [d];exact h.da,by rw [p];exact h.pa,by rw [mode];exact h.lazyReady,?_⟩
  rw [mode,d,p]
  simpa only [TopSeek.complete,word,dx,py,MachineState.getMem,keep.mem] using h.complete

theorem child_regs (keep : Kept s v) (frame : v.getReg .x4 = s.getReg .x4)
    (ch : Children v t) :
    t.getReg .x9 = draw s ∧ t.getReg .x8 = other s ∧
    (t.getReg .x13).toNat = fieldNat s 0 ∧ t.getReg .x14 = side (t.getReg .x13) := by
  have fields (n : Nat) : field v n = field s n := by
    simp only [field,frame,word,MachineState.getMem,keep.mem]
  exact ⟨by rw [ch.drawn,draw,draw,fields,fields],
    by rw [ch.partner,other,other,fields,fields],
    by rw [ch.step,fields,step_eq],by rw [ch.bit,ch.step]⟩

#print axioms Geometry.fields
#print axioms child_regs
end Alias29.U2752.JoinPick
