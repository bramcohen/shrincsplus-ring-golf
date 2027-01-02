import SignLogRetainedAtHit2752
import SignLogCapIssuePeel2752

/-! See SignLogRetainedSearch2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Issue (ownerStop haltRun)
open Issue.Opening (log_not_issued)
open Alias29.U2752.LogCap (HasCounts)
open SignerLog.Scan (Succeeds)
variable {x : Paid} {d w z a b s i u : MachineState} {y : ℕ}

theorem Live.Hit.selected (hit : Live.Hit x a b i)
    (front : Front x d w y u z a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (paid : PaidKept x) :
    CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i := by
  obtain ⟨h,A,c,L,l,r,eq,view,keep,roots,reads,done,one⟩ := hit
  obtain ⟨R,head⟩ := front.keptHead launch ready keep roots reads done one
  obtain ⟨C,_⟩ := view.writeTable eq paid launch head
  exact (C.records front keep).selected front launch keep

/-- Use one owner pair for both the stopped driver and physical issuance. -/
theorem ownerResultsOfPair (f : Front x d w y u z a b) (launch : Launch x d w)
    (paid : PaidKept x) (ready : nextReady x d w .ht0 y u)
    (tail : pairBudgetFor (Live.SuccessAt x a b) x.h x.p a b 666311421
      (CYCLE_LIMIT - 33688580)) :
    (finished x.h ownerStop (.leaf x.p) (model x y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      ∃ i, CapIssue.Arrived u x.h i ∧
        CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i) := by
  obtain ⟨i,left,il⟩ := f.left
  obtain ⟨j,path,jl⟩ := f.permittedRun
  have room : 33688580 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump path
  have pair : pairBudgetFor (Live.SuccessAt x a b) x.h x.p z (model x y) 700000000 CYCLE_LIMIT :=
    tail.prepend left f.lower f.counts f.kept both (by omega) (by omega)
  have counted : pairBudget x.h x.p z (model x y) 700000000 CYCLE_LIMIT :=
    pair.mono (fun _ hit => hit.1)
  refine ⟨ownerBodyFromPair (v := x.v) (r := x.r) (a := x.a) (p := x.p) (y := y)
    f.pre f.frame f.table f.topBank counted, ?_⟩
  intro yes
  obtain ⟨m,v,n,r,real,right,alt⟩ := pair
  rcases alt with ⟨success,_,_,_⟩ | ⟨k,l,_,cut,_,_,_,_,_,bound⟩
  · exact ⟨m,CapIssue.arrived_of_prefix (f.pre.trans real),success.2.selected f launch ready paid⟩
  · obtain ⟨endState,stop,_,pc,_,_,_⟩ := ownerCut x.h v l cut
    have last : Issue.Endpoint image ownerStop endState := .inl (.inl pc)
    have got := Issue.owner_issue (h := x.h) (v := x.v) (r := x.r) (a := x.a)
      (p := x.p) (target := y) yes
    have state : (haltRun x.h (ownerStart x.v x.r x.a x.p y)).1 = endState :=
      (Issue.owner_result (right.1.trans stop) last bound).1
    rw [state,log_not_issued endState pc] at got
    contradiction

theorem Launch.ownerSelected (launch : Launch x d w) (paid : PaidKept x)
    (ready : nextReady x d w .ht0 y u)
    (yes : (evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some ()) :
    ∃ i, CapIssue.Arrived u x.h i ∧
      CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i := by
  obtain ⟨z,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  have tail := Live.pairedSeeksHit f rows launch (startupBanksOfPaid x).2
  exact (ownerResultsOfPair f launch paid ready tail).2 yes

#print axioms Live.Hit.selected
#print axioms ownerResultsOfPair
#print axioms Launch.ownerSelected
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
