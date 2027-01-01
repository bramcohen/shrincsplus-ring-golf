import HT3LaunchAppendedStack
import HT3LaunchOfferFrame
import HT3WorkspaceFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

A completed lazy tip insertion carries the caller state of the launch forward from the offer. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Appended.callerState {m : Mode} {h : Hash} {entry s u v y : MachineState} {a d : Word}
    {w : List Word} {j n : Nat} (b : Appended m h s u v y w j a d n)
    (state : CallerState entry u) : CallerState entry y := by
  have limit : (v.getReg .x8).toNat + 32 ≤ 0x830000 := by
    rw [b.offer.slot]
    exact b.offer.input.high.2.1
  exact state.move b.stack (CallerFrame.trans b.offer.callerFrame
    (CallerFrame.twins b.twins b.offer.layout b.offer.frame b.offer.input.bounds.2.le limit))

#print axioms Appended.callerState
end Alias29.U2752.HT3.Launch.Group
