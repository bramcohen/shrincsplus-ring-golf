import HT3LiveTipLimit
import HT3LiveTableFinish

/-! Statement and proofs; built by the lead before landing.

At a live heap whose protected words agree with an installation state, the end word of the current frame at
a tip is below its limit word, as an unsigned comparison. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {u y : MachineState} {w : List Word}

theorem live_tip_room {j : Nat} {d : Word} (tip : tipAt w j d) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) (frame : u.getReg .x4 = Frames.addr j) :
    (TopSeek.field u 4).ult (TopSeek.field u 8) = true := by
  rw [live_tip_limit tip fields mem frame]
  have fin := table_finish tip.1 fields mem
  unfold TopSeek.field
  rw [frame,fin]
  exact tip.2.2.2.2

#print axioms live_tip_room
end Alias29.U2752.HT3.Launch.Group
