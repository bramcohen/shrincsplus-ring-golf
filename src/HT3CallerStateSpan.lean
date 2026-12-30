import HT3Workspace2752
import SignPathStages

/-! Statement and proofs; built by the lead before landing.

The path section of the packer's inputs, from 0x70d80 to 0x710e0, is kept by the caller frame and by the caller state of the HT3 launch. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {entry s t : MachineState}

theorem CallerFrame.span (f : CallerFrame s t) : Signer.Scan.PathWire.Span s t :=
  fun x lo hi => f x (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem CallerState.span (a : CallerState entry t) : Signer.Scan.PathWire.Span entry t :=
  fun x lo hi => a.packer x (by omega) hi

#print axioms CallerFrame.span
#print axioms CallerState.span
end Alias29.U2752.HT3.Launch
