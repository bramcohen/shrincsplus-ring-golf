import HT3LaunchRefillMatch2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the refill step adds at most 219 steps to a step count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.signer_step_limit {h : Hash} {s x z t : MachineState} {i p : Nat}
    (a : AfterRefill .sign h s x z t i) (hp : p ≤ 31227766) :
    p+i ≤ 31227985 := by
  have hc := a.cost
  omega

#print axioms AfterRefill.signer_step_limit
end Alias29.U2752.HT3.Launch.Group
