import HT3LiveFourthSeekBound

/-! Statement and proofs; built by the lead before landing.

In sign mode, the fourth seek adds at most 342 steps to a step count within the signer limit. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.signer_step_limit {h : Hash} {s v : MachineState} {k p : Nat}
    (f : FourthSeek .sign h s v k) (hp : p ≤ 31226469) :
    p+(312+k) ≤ 31226811 := by
  have hk := f.count_le
  omega

#print axioms FourthSeek.signer_step_limit
end Alias29.U2752.HT3.Launch
