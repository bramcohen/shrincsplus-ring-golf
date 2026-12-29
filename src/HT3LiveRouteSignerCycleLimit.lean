import HT3LaunchRoute2752

/-! Statement and proofs; built by the lead before landing.

A signing route adds at most 287 cycles to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Route.signer_cycle_limit {h : Hash} {s v x z y : MachineState} {i j n q : Nat}
    (a : Route .sign h s v x z y i j n) (hp : q ≤ 89051089) : q+j ≤ 89051376 := by
  obtain ⟨ci,cj,cap⟩ := a.cost
  omega

#print axioms Route.signer_cycle_limit
end Alias29.U2752.HT3.Launch.Group
