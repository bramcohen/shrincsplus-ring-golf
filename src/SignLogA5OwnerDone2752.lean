import SignLogA5PairedBody2752
import SignLogA5Startup2752

/-! See SignLogA5Startup2752.md. -/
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

def ownerBodyGoal : Prop :=
  ∀ (x : Paid) (d w : MachineState), Launch x d w →
    ∀ y u, nextReady x d w .ht0 y u →
      finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1)

theorem ownerBody : ownerBodyGoal := by
  intro x d w launch y u ready
  obtain ⟨done,hit,miss⟩ := ownerBodyBank launch ready (startupBanksOfPaid x).2
  refine ⟨done,hit,fun e => ?_⟩
  obtain ⟨back,counts,_⟩ := miss e
  exact ⟨back,counts⟩

#print axioms ownerBody
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
