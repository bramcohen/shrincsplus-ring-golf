import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose untouched words agree with an installation state, the triple word of an installed tip
frame whose word at offset 40 is untouched is the truncated address of its triple buffer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_tip_triple {j : Nat} (fields : Frames.Fields j y) (lo : 412 ≤ j) (hi : j < 824)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q)
    (tip : untouched w (Frames.addr j + 40)) :
    TopSeek.word u (Frames.addr j) 40 = ((buf j).truncate 32).zeroExtend 64 := by
  have node := frame_bounds (j := j) (by omega) hi
  have a : alignToDword (BitVec.ofNat 64 40) = 40 := by decide
  exact (live_word mem j 40 node.1.align (by rw [a]; exact tip)).trans
    (congrArg (BitVec.zeroExtend 64) (fields.triple lo))

#print axioms live_tip_triple
end Alias29.U2752.HT3.Launch.Group
