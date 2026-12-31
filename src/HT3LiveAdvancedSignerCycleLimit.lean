import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

In sign mode, the advanced lazy state adds at most 441 cycles to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.signer_cycle_limit {h : Hash} {s x z y t f : MachineState} {i k j q : Nat}
    (b : Advanced .sign h s x z y t f i k j) (hq : q ≤ 89051089) :
    q+(k+294)+(j+147) ≤ 89051884 := by
  have upper := b.cost.2
  omega

#print axioms Advanced.signer_cycle_limit
end Alias29.U2752.HT3.Launch.Group.Lazy
