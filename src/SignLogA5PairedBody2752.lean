import SignLogRingReadSeek2752
import SignLogA5Induction2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

theorem ownerBodyBank {x : Paid} {d w u : MachineState} {y : ℕ}
    (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) (init : nextBank .ht0 x.v) :
    finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      Succeeds image x.h u (700000359+1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
      Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
      HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1) := by
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  exact ownerBodyFromSeeks f (Live.pairedSeeks f rows launch init)

#print axioms ownerBodyBank
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
