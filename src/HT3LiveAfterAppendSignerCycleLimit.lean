import HT3LaunchAfterAppend2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the append adds at most 593 cycles to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AfterAppend.signer_cycle_limit {h : Hash} {s x z t w : MachineState} {i k q : Nat}
    (a : AfterAppend .sign h s x z t w i k) (hp : q ≤ 89051089) :
    q+(k+294) ≤ 89051682 := by
  have bounds := a.cost
  omega

#print axioms AfterAppend.signer_cycle_limit
end Alias29.U2752.HT3.Launch.Group
