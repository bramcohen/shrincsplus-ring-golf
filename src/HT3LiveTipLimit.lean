import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the limit word of the current frame
at a tip is its installed limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word} {d : Word}

theorem live_tip_limit {j : Nat} (tip : tipAt w j d) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) (frame : u.getReg .x4 = Frames.addr j) :
    TopSeek.field u 8 = ((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64 := by
  obtain ⟨base,_,lim,_⟩ := tip
  obtain ⟨lo,hi,_⟩ := base
  have node := frame_bounds (j := j) (by omega) hi
  have a : alignToDword (BitVec.ofNat 64 8) = 8 := by decide
  unfold TopSeek.field
  rw [frame]
  exact (live_word mem j 8 node.1.align (by rw [a]; exact lim)).trans
    (congrArg (BitVec.zeroExtend 64) fields.limit)

#print axioms live_tip_limit
end Alias29.U2752.HT3.Launch.Group
