import HT3LiveFourthSeekBound

/-! Statement and proofs; built by the lead before landing.

In sign mode, the fourth seek adds at most 753 cycles to a cycle count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.signer_cycle_limit {h : Hash} {s v : MachineState} {k q : Nat}
    (f : FourthSeek .sign h s v k) (hp : q ≤ 89047881) :
    q+(753+k) ≤ 89048664 := by
  have hk := f.count_le
  omega

#print axioms FourthSeek.signer_cycle_limit
end Alias29.U2752.HT3.Launch
