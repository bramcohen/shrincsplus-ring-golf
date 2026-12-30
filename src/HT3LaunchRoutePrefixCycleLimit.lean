import HT3LaunchRoute2752

/-! Statement and proofs; built by the lead before landing.

In sign mode the cycle count of the route's prefix stays within the priced bound. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Route.prefix_cycle_limit {h : Hash} {w v x z y : MachineState} {i j n k : Nat}
    (a : Route .sign h w v x z y i j n) (hk : k ≤ 30) :
    3178+k+j ≤ 3274+221*n := by
  obtain ⟨hi, hj, hn⟩ := a.cost
  omega

#print axioms Route.prefix_cycle_limit
end Alias29.U2752.HT3.Launch.Group
