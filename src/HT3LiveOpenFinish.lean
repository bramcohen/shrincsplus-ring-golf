import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the end word of an open row is the
installed list address of its frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_open_finish {j : Nat} (ok : openRow w j) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    TopSeek.word u (Frames.addr j) 4 = ((Frames.lists j).truncate 32).zeroExtend 64 := by
  obtain ⟨h2,hj,start,_,_,_⟩ := ok
  have node := frame_bounds (j := j) (by omega) (by omega)
  have a : alignToDword (BitVec.ofNat 64 4) = 0 := by decide
  exact (live_word mem j 4 node.1.align (by rw [a]; exact start)).trans
    (congrArg (BitVec.zeroExtend 64) fields.finish)

#print axioms live_open_finish
end Alias29.U2752.HT3.Launch.Group
