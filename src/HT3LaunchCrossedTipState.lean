import HT3LaunchCrossedState
import HT3LaunchTipState

/-! Statement and proofs; built by the lead before landing.

A crossing followed by the tip of its right side carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Crossed.tip_callerState {m : Mode} {h : Hash} {entry s t u f : MachineState}
    (cross : Crossed m s t u (addr 520 :: upperWrites) 260 0x4bc690)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (state : CallerState entry t) : CallerState entry f :=
  Tip.callerState cross.next tip (cross.callerState (by decide) state)

#print axioms Crossed.tip_callerState
end Alias29.U2752.HT3.Launch.Group
