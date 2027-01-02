import SignLogRetainedPaidVisit2752
import SignLogRetainedLowerBank2752
import SignLogRetainedVisitCompose2752
import SignLogCapBridge2752

/-! See AltStoppedPhysicalLaunch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Issue (treeRun ownerStop haltRun)
open CapIssue (Arrived SelectedAt packetKey)
open SignerLog.Scan (Succeeds)
open LogCap (HasCounts)
open Uniform2752.SignRows (Stages)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

def OpenOwnerResults : Prop :=
  ∀ {x : Paid} {d w u : MachineState} {y : ℕ}, PaidKept x → Launch x d w →
    nextReady x d w .ht0 y u →
    (finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      ∃ i, Arrived u x.h i ∧ SelectedAt x.entry x.h x.m (packetKey x.h x.roots) x.n i)

theorem successStages {T : Stages ℕ Unit} {h : Hash} {p : Place}
    (ok : T.outcome h p = .inr ()) :
    (T.r3 h p).2.1 = true ∧ (T.r2 h p).2.1 = true ∧
    (T.r1 h p).2.1 = true ∧ (T.r0 h p).2 = some () := by
  unfold Stages.outcome at ok
  split at ok
  next h3 =>
    split at ok
    next h2 =>
      split at ok
      next h1 =>
        cases e : (T.r0 h p).2 with
        | none => rw [e] at ok; contradiction
        | some val => cases val; exact ⟨h3,h2,h1,rfl⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem openPaidLaunchOfOwner (ownerResults : OpenOwnerResults) : OpenPaidLaunch := by
  intro x d w paid launch
  obtain ⟨⟨reached,compared,bank⟩,ready⟩ := launchVisitThroughOwner
    (x := x) (d := d) (w := w)
    (fun l y u inc => lowerBodyBank (l := l) (y := y) (u := u) launch inc)
    (fun _ _ inc => (ownerResults paid launch inc).1)
  refine ⟨reached,compared,bank,?_⟩
  intro out
  obtain ⟨h3,h2,h1,ownerHit⟩ := successStages out
  obtain ⟨i,reachedOwner,selected⟩ := (ownerResults paid launch (ready h3 h2 h1)).2 ownerHit
  exact ((arrivedRun x.h w .first).trans reachedOwner).continueWith
    (CapIssue.selected_path i selected (.next rfl))

#print axioms successStages
#print axioms openPaidLaunchOfOwner
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
