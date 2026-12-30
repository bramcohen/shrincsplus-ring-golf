import SignLogRingReadCopy2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.Signer.Scan
variable {x : Paid} {d w u : MachineState} {y : ℕ}

theorem firstSeeksWithRows (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b ∧ OrdinaryRows x a := by
  obtain ⟨s,a,b,f,log⟩ := firstSeeksLogged launch ready
  exact ⟨s,a,b,f,(RowRead.fromLog f launch log).rows ⟨d,w,y,u,s,b,f,launch,log⟩⟩

#print axioms firstSeeksWithRows
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
