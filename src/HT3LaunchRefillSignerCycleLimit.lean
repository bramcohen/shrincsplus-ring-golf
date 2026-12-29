import HT3LaunchRefillMatch2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the refill adds at most 366 cycles, with the one block surcharge, to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterRefill.signer_cycle_limit {h : Hash} {s x z t : MachineState} {i q : Nat}
    (a : AfterRefill .sign h s x z t i) (hq : q ≤ 89051089) :
    q+(i+147) ≤ 89051455 := by
  have hc := a.cost
  omega

#print axioms AfterRefill.signer_cycle_limit
end Alias29.U2752.HT3.Launch.Group
