import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the limit word of an installed
frame whose word at offset 8 is untouched is its installed limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_row_limit {j : Nat} (fields : Frames.Fields j y) (h2 : 2 ≤ j) (hj : j < 412)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q)
    (fresh : untouched w (Frames.addr j + 8)) :
    TopSeek.word u (Frames.addr j) 8 =
      ((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64 := by
  have node := frame_bounds (j := j) (by omega) (by omega)
  have a : alignToDword (BitVec.ofNat 64 8) = 8 := by decide
  exact (live_word mem j 8 node.1.align (by rw [a]; exact fresh)).trans
    (congrArg (BitVec.zeroExtend 64) fields.limit)

#print axioms live_row_limit
end Alias29.U2752.HT3.Launch.Group
