import HT3LaunchAppend2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

A completed lazy tip insertion keeps every caller address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Appended.callerFrame {m : Mode} {h : Hash} {s u v y : MachineState} {a d : Word}
    {w : List Word} {j n : Nat} (b : Appended m h s u v y w j a d n) : CallerFrame v y := by
  have limit : (v.getReg .x8).toNat + 32 ≤ 0x830000 := by
    rw [b.offer.slot]
    exact b.offer.input.high.2.1
  exact CallerFrame.twins b.twins b.offer.layout b.offer.frame b.offer.input.bounds.2.le limit

#print axioms Appended.callerFrame
end Alias29.U2752.HT3.Launch.Group
