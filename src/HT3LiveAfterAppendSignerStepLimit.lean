import HT3LaunchAfterAppend2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the append adds at most 299 steps to a step count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterAppend.signer_step_limit {h : Hash} {s x z t w : MachineState} {i k p : Nat}
    (a : AfterAppend .sign h s x z t w i k) (hp : p ≤ 31227766) :
    p+k ≤ 31228065 := by
  have bounds := a.cost
  omega

#print axioms AfterAppend.signer_step_limit
end Alias29.U2752.HT3.Launch.Group
