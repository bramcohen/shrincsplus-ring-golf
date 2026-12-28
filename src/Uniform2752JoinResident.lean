import Uniform2752JoinControl

/-! A completed child lives above the current producer's allocation.
Its frame is below that allocation and after the current frame. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open JoinRecover (Child)
open TopSeek (stateAddr word Span)
open TopBatch (w small)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

structure Resident (s : MachineState) (d cap m : Nat) (x : Word) (c : Child) : Prop where
  frame : Span x 64
  afterFrame : (s.getReg .x4).toNat+64 ≤ x.toNat
  before : x.toNat+64 ≤ d
  base : (TopSeek.first s x).toNat = c.start
  endEq : (word s x 44).toNat = c.start+32*c.first.length
  localBase : d+32*cap ≤ c.start
  aligned : c.start%8 = 0
  bound : c.start+32*c.first.length ≤ 2^24
  data : JoinBand.Stored s c.start m c.value c.first

variable {s t : MachineState} {d cap m k : Nat} {head tree x : Word} {c : Child}

theorem Resident.move (h : Resident s d cap m x c) (ctl : Control s d cap k head tree)
    (keep : Stable s t d cap) : Resident t d cap m x c := by
  have low := ctl.frame.lo
  have mark := ctl.mark
  have late := h.afterFrame
  have early := h.before
  have room := ctl.space
  have first : t.getMem x = s.getMem x :=
    keep.keep _ (.inr (by omega)) (by intro e;rw [e] at late;omega)
      (by intro e;rw [e] at late;omega) (.inl (by omega))
  have off : (x+40).toNat = x.toNat+40 := by
    rw [BitVec.toNat_add_of_lt (by change x.toNat+40 < 2^64;omega)]
    rfl
  have endMem : t.getMem (x+40) = s.getMem (x+40) :=
    keep.keep _ (.inr (by omega))
      (by intro e;have := congrArg BitVec.toNat e;omega)
      (by intro e;have := congrArg BitVec.toNat e;omega) (.inl (by omega))
  have same : word t x 44 = word s x 44 := by
    change (extractWord32 (t.getMem (x+40)) 1).zeroExtend 64 =
      (extractWord32 (s.getMem (x+40)) 1).zeroExtend 64
    rw [endMem]
  refine ⟨h.frame,by rw [keep.frame];exact late,early,?_,by rw [same,h.endEq],
    h.localBase,h.aligned,h.bound,?_⟩
  · rw [TopSeek.first,first]
    exact h.base
  · have := h.localBase
    have := h.bound
    intro i hi
    have pos : (w (c.start+32*i)).toNat = c.start+32*i := small (by omega)
    have cell (v : Word) (hv : v.toNat ≤ 24) :
        t.getMem (w (c.start+32*i)+v) = s.getMem (w (c.start+32*i)+v) := by
      have addr : (w (c.start+32*i)+v).toNat = c.start+32*i+v.toNat := by
        rw [BitVec.toNat_add_of_lt (by omega),pos]
      exact keep.keep _ (.inr (by omega)) (by intro e;rw [e] at addr;omega)
        (by intro e;rw [e] at addr;omega) (.inr (by omega))
    have zero := cell 0#64 (by decide)
    rw [BitVec.add_zero] at zero
    have old := h.data i hi
    exact ⟨by rw [JoinWrite.At,zero,cell 8 (by decide)];exact old.value,
      by rw [cell 24 (by decide)];exact old.label,
      by rw [cell 24 (by decide)];exact old.flag⟩

theorem Resident.served (h : Resident s d cap m x c) (ctl : Control s d cap k head tree)
    (n : Nat) : Served s c m n := by
  have := ctl.frame.lo
  have := ctl.before
  have := h.localBase
  exact Served.full (by omega) h.bound h.aligned h.data

#print axioms Resident.move
end Alias29.U2752.JoinPick
