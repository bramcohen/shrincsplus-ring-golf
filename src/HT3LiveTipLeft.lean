import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose untouched words agree with an installation state, the left word of an installed
tip frame whose word at offset 16 is untouched is zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_tip_left {j : Nat} (fields : Frames.Fields j y) (lo : 412 ≤ j) (hi : j < 824)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q)
    (fresh : untouched w (Frames.addr j + 16)) :
    TopSeek.word u (Frames.addr j) 16 = 0 := by
  have node := frame_bounds (j := j) (by omega) hi
  have a : alignToDword (BitVec.ofNat 64 16) = 16 := by decide
  have left := fields.left
  rw [if_neg (by omega)] at left
  have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0 : Word))) = 0 := by decide
  exact ((live_word mem j 16 node.1.align (by rw [a]; exact fresh)).trans
    (congrArg (BitVec.zeroExtend 64) left)).trans zero

#print axioms live_tip_left
end Alias29.U2752.HT3.Launch.Group
