import Uniform2752JoinSides

/-! A lazy draw needs only the two prefixes already delivered. The
COMPLETE words can still be unset when the partner range is computed. -/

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

structure Available (s : MachineState) (x : Word) (c : Child) (m n : Nat) : Prop where
  frame : TopSeek.Span x 64
  base : (TopSeek.first s x).toNat = c.start
  size : n ≤ c.first.length
  data : Served s c m n

variable {s : MachineState} {l r : Child} {m : Nat}

theorem lazy_geometry (left : Available s (field s 16) l m ((fieldNat s 0+2)/2))
    (right : Available s (field s 16+64) r m ((fieldNat s 0+1)/2))
    (mode : s.getReg .x7 = 0) (fit : fieldNat s 0 < 2^32) :
    Geometry s (draw s) (other s) l.first.length r.first.length (fieldNat s 0) ∧
    (TopSeek.first s (draw s)).toNat = (if fieldNat s 0%2 = 0 then l.start else r.start) ∧
    (TopSeek.first s (other s)).toNat = partner l r (fieldNat s 0) := by
  have off : TopSeek.batch s ≠ true := by rw [TopSeek.batch,mode];decide
  have hl := left.size
  have hr := right.size
  rw [(sides s).1,(sides s).2,partner]
  by_cases even : fieldNat s 0%2 = 0
  · simp only [if_pos even]
    refine ⟨⟨left.frame,right.frame,?_,?_,?_,?_,fit,fun _ => ?_,
      fun h => (off h).elim⟩,left.base,right.base⟩
    · rw [left.base,draws,if_pos even];exact left.data.high
    · rw [right.base,others,if_pos even];exact right.data.high
    · rw [left.base];exact left.data.aligned
    · rw [right.base];exact right.data.aligned
    · rw [draws,others,if_pos even,if_pos even,Uniform2752.JoinBounds.count];omega
  · simp only [if_neg even]
    refine ⟨⟨right.frame,left.frame,?_,?_,?_,?_,fit,fun _ => ?_,
      fun h => (off h).elim⟩,right.base,left.base⟩
    · rw [right.base,draws,if_neg even];exact right.data.high
    · rw [left.base,others,if_neg even];exact left.data.high
    · rw [right.base];exact right.data.aligned
    · rw [left.base];exact left.data.aligned
    · rw [draws,others,if_neg even,if_neg even,Uniform2752.JoinBounds.count];omega

#print axioms lazy_geometry
end Alias29.U2752.JoinPick
