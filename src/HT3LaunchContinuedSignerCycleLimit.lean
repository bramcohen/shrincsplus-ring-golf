import HT3LaunchRefilled2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, a continued refill adds at most 341 cycles to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Continued.signer_cycle_limit {h : Hash} {s x z y : MachineState} {i q : Nat}
    (c : Continued .sign h s x z y i) (hq : q ≤ 89051089) :
    q+(i+147) ≤ 89051430 := by
  have hc := c.cost
  omega

#print axioms Continued.signer_cycle_limit
end Alias29.U2752.HT3.Launch.Group
