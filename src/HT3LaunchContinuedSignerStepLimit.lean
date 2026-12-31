import HT3LaunchRefilled2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the continued lazy state adds at most 194 steps to a step count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Continued.signer_step_limit {h : Hash} {s x z y : MachineState} {i p : Nat}
    (c : Continued .sign h s x z y i) (hp : p ≤ 31227766) :
    p+i ≤ 31227960 := by
  have hc := c.cost
  omega

#print axioms Continued.signer_step_limit
end Alias29.U2752.HT3.Launch.Group
