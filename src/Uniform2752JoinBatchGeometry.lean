import Uniform2752JoinRawGeometry

/-! A completed child advertises a saved physical prefix. Its
filtered list and the final END are independent of this length. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPartner (width)
open JoinLoop (fieldNat Updated)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {s t r : MachineState} {b : Word} {nx ny a u v : Nat}

open Uniform2752.JoinBounds (draws others)

structure Completed (s : MachineState) (x : Word) (d n : Nat) : Prop where
  frame : Span x 64
  base : (TopSeek.first s x).toNat = d
  saved : (word s x 44).toNat = d+32*n
  high : d+32*n ≤ 2^24
  aligned : d%8 = 0

theorem batch_geometry (left : Completed s (field s 16) u nx)
    (right : Completed s (field s 16+64) v ny) (on : batch s = true)
    (fit : fieldNat s 0 < 2^32) :
    Geometry s (draw s) (other s) nx ny (fieldNat s 0) ∧
    (TopSeek.first s (draw s)).toNat = (if fieldNat s 0%2 = 0 then u else v) ∧
    (TopSeek.first s (other s)).toNat = (if fieldNat s 0%2 = 0 then v else u) := by
  rw [(sides s).1,(sides s).2]
  by_cases even : fieldNat s 0%2 = 0
  · simp only [if_pos even]
    refine ⟨⟨left.frame,right.frame,?_,?_,?_,?_,fit,by simp [on],fun _ => ?_⟩,left.base,right.base⟩
    · rw [left.base,draws,if_pos even];exact left.high
    · rw [right.base,others,if_pos even];exact right.high
    · rw [left.base];exact left.aligned
    · rw [right.base];exact right.aligned
    · rw [draws,others,if_pos even,if_pos even,left.base,right.base];exact ⟨left.saved,right.saved⟩
  · simp only [if_neg even]
    refine ⟨⟨right.frame,left.frame,?_,?_,?_,?_,fit,by simp [on],fun _ => ?_⟩,right.base,left.base⟩
    · rw [right.base,draws,if_neg even];exact right.high
    · rw [left.base,others,if_neg even];exact left.high
    · rw [right.base];exact right.aligned
    · rw [left.base];exact left.aligned
    · rw [draws,others,if_neg even,if_neg even,left.base,right.base];exact ⟨right.saved,left.saved⟩

#print axioms batch_geometry
end Alias29.U2752.JoinPick
