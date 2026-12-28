import Uniform2752JoinAvailable

/-! Row geometry needs only the physical lengths. No completed lists
or hash-dependent values enter the address calculation. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinBounds (draws others)
open JoinLoop (fieldNat)
open TopSeek (draw other offset side field)
open JoinRecover (Child)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

structure RawList (s : MachineState) (x : Word) (d len used : Nat) : Prop where
  frame : TopSeek.Span x 64
  base : (TopSeek.first s x).toNat = d
  size : used ≤ len
  high : d+32*len ≤ 2^24
  aligned : d%8 = 0

variable {s : MachineState} {u v nx ny : Nat}

theorem raw_geometry (left : RawList s (field s 16) u nx ((fieldNat s 0+2)/2))
    (right : RawList s (field s 16+64) v ny ((fieldNat s 0+1)/2))
    (mode : s.getReg .x7 = 0) (fit : fieldNat s 0 < 2^32) :
    Geometry s (draw s) (other s) nx ny (fieldNat s 0) ∧
    (TopSeek.first s (draw s)).toNat = (if fieldNat s 0%2 = 0 then u else v) ∧
    (TopSeek.first s (other s)).toNat = (if fieldNat s 0%2 = 0 then v else u) := by
  have off : TopSeek.batch s ≠ true := by rw [TopSeek.batch,mode];decide
  have hl := left.size
  have hr := right.size
  rw [(sides s).1,(sides s).2]
  by_cases even : fieldNat s 0%2 = 0
  · simp only [if_pos even]
    refine ⟨⟨left.frame,right.frame,?_,?_,?_,?_,fit,fun _ => ?_,
      fun h => (off h).elim⟩,left.base,right.base⟩
    · rw [left.base,draws,if_pos even];exact left.high
    · rw [right.base,others,if_pos even];exact right.high
    · rw [left.base];exact left.aligned
    · rw [right.base];exact right.aligned
    · rw [draws,others,if_pos even,if_pos even,Uniform2752.JoinBounds.count];omega
  · simp only [if_neg even]
    refine ⟨⟨right.frame,left.frame,?_,?_,?_,?_,fit,fun _ => ?_,
      fun h => (off h).elim⟩,right.base,left.base⟩
    · rw [right.base,draws,if_neg even];exact right.high
    · rw [left.base,others,if_neg even];exact left.high
    · rw [right.base];exact right.aligned
    · rw [left.base];exact left.aligned
    · rw [draws,others,if_neg even,if_neg even,Uniform2752.JoinBounds.count];omega

#print axioms raw_geometry
end Alias29.U2752.JoinPick
