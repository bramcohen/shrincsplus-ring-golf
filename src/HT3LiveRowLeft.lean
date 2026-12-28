import HT3LaunchDrain2752
import HT3FrameAddrRoundtrip

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the left word of an installed
frame below 412 whose word at offset 16 is untouched is the address of the left child. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_row_left {j : Nat} (fields : Frames.Fields j y) (h2 : 2 ≤ j) (hj : j < 412)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q)
    (fresh : untouched w (Frames.addr j + 16)) :
    TopSeek.word u (Frames.addr j) 16 = Frames.addr (2*j) := by
  have node := frame_bounds (j := j) (by omega) (by omega)
  have a : alignToDword (BitVec.ofNat 64 16) = 16 := by decide
  have left := fields.left
  rw [if_pos hj] at left
  exact ((live_word mem j 16 node.1.align (by rw [a]; exact fresh)).trans
    (congrArg (BitVec.zeroExtend 64) left)).trans (Frames.addr_roundtrip (j := 2*j) (by omega))

#print axioms live_row_left
end Alias29.U2752.HT3.Launch.Group
