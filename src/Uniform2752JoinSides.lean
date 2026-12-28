import Uniform2752JoinResident

/-! STEP bit zero selects the left frame. Its sibling is exactly
64 bytes later. In both cases the length test reads the two COMPLETE
words of the already finished children. -/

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

variable {s : MachineState} {l r : Child} {m d cap : Nat}

theorem sides (s : MachineState) :
    (draw s = if fieldNat s 0%2 = 0 then field s 16 else field s 16+64) ∧
    (other s = if fieldNat s 0%2 = 0 then field s 16+64 else field s 16) := by
  have parity : (side (field s 24)).toNat = fieldNat s 0%2 := by
    rw [side,BitVec.toNat_and,step_eq]
    exact Nat.and_one_is_mod _
  by_cases even : fieldNat s 0%2 = 0
  · have zero : side (field s 24) = 0 := BitVec.eq_of_toNat_eq (parity.trans even)
    have off : offset (field s 24) = 0 := by rw [offset,zero];decide
    rw [draw,other,off,if_pos even,if_pos even,show (0 : Word) ^^^ 64 = 64 by decide]
    simp
  · have one : side (field s 24) = 1 := BitVec.eq_of_toNat_eq (by change _ = 1;omega)
    have off : offset (field s 24) = 64 := by rw [offset,one];decide
    rw [draw,other,off,if_neg even,if_neg even,show (64 : Word) ^^^ 64 = 0 by decide]
    simp

theorem resident_geometry (left : Resident s d cap m (field s 16) l)
    (right : Resident s d cap m (field s 16+64) r)
    (mode : s.getReg .x7 = 1) (fit : fieldNat s 0 < 2^32) :
    Geometry s (draw s) (other s) l.first.length r.first.length (fieldNat s 0) ∧
    (TopSeek.first s (draw s)).toNat = (if fieldNat s 0%2 = 0 then l.start else r.start) ∧
    (TopSeek.first s (other s)).toNat = partner l r (fieldNat s 0) := by
  have lazyFalse : TopSeek.batch s ≠ false := by rw [TopSeek.batch,mode];decide
  rw [(sides s).1,(sides s).2,partner]
  by_cases even : fieldNat s 0%2 = 0
  · simp only [if_pos even]
    refine ⟨⟨left.frame,right.frame,?_,?_,?_,?_,fit,fun h => (lazyFalse h).elim,
      fun _ => ?_⟩,left.base,right.base⟩
    · rw [left.base,draws,if_pos even];exact left.bound
    · rw [right.base,others,if_pos even];exact right.bound
    · rw [left.base];exact left.aligned
    · rw [right.base];exact right.aligned
    · rw [left.base,right.base,draws,others,if_pos even,if_pos even]
      exact ⟨left.endEq,right.endEq⟩
  · simp only [if_neg even]
    refine ⟨⟨right.frame,left.frame,?_,?_,?_,?_,fit,fun h => (lazyFalse h).elim,
      fun _ => ?_⟩,right.base,left.base⟩
    · rw [right.base,draws,if_neg even];exact right.bound
    · rw [left.base,others,if_neg even];exact left.bound
    · rw [right.base];exact right.aligned
    · rw [left.base];exact left.aligned
    · rw [right.base,left.base,draws,others,if_neg even,if_neg even]
      exact ⟨right.endEq,left.endEq⟩

#print axioms resident_geometry
end Alias29.U2752.JoinPick
