import SignLogA5History2752
import SignLogA5Permit2752
import SignLogChoicePair2752
import SignLogFailureCounts2752
import SignLogPathCalls2752
import SignLogIndexedChoice2752

/-! See SignLogRetainedVisitCompose2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex)
open Issue (treeRun ownerStop haltRun)
open Uniform2752.Asked (calls_bind calls_pure)
open LogCap (HasCounts ComparedVisit)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

theorem launchVisitThroughOwner {x : Paid} {d w : MachineState}
    (lower : ∀ (l : Layer) (y : ℕ) (u : MachineState), incoming x d w l y u →
      finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
      Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
        (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1)
    (ownerProof : ∀ (y : ℕ) (u : MachineState), nextReady x d w .ht0 y u →
      finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1)) :
    let T := (program x.v).S x.r x.a
    (Reached x.h T x.p ∧ ComparedVisit x.h w T x.p 2794000000 ∧
      ∀ f, T.outcome x.h x.p = .inl f → BankFrom x.old (runPrefix x.h w f).1) ∧
    (let u := (treeRun x.h w .ht2).1
     let v := (treeRun x.h u .ht1).1
     let z := (treeRun x.h v .ht0).1
     ∀ (_ : (T.r3 x.h x.p).2.1 = true) (_ : (T.r2 x.h x.p).2.1 = true)
       (_ : (T.r1 x.h x.p).2.1 = true), nextReady x d w .ht0 (T.r1 x.h x.p).2.2 z) := by
  intro T
  let u := (treeRun x.h w .ht2).1
  let v := (treeRun x.h u .ht1).1
  let z := (treeRun x.h v .ht0).1
  have third := lower .ht2 0 w ⟨rfl,rfl⟩
  have top (h3 : (T.r3 x.h x.p).2.1 = true) :
      nextReady x d w .ht2 (T.r3 x.h x.p).2.2 u :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := w) (fun c => (0,0,c,x.p.2.2.2))
      0 x.p.2.2.1 .ht2 0 third.2.1.pass h3).1.1
  have second (h3 : (T.r3 x.h x.p).2.1 = true) :=
    lower .ht1 (T.r3 x.h x.p).2.2 u (top h3)
  have mid (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :
      nextReady x d w .ht1 (T.r2 x.h x.p).2.2 v :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u) (fun b => (0,b,x.p.2.2))
      0 x.p.2.1 .ht1 (T.r3 x.h x.p).2.2 (second h3).2.1.pass h2).1.1
  have first (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :=
    lower .ht0 (T.r2 x.h x.p).2.2 v (mid h3 h2)
  have near (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true)
      (h1 : (T.r1 x.h x.p).2.1 = true) :
      nextReady x d w .ht0 (T.r1 x.h x.p).2.2 z :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := v) (fun a => (a,x.p.2))
      0 x.p.1 .ht0 (T.r2 x.h x.p).2.2 (first h3 h2).2.1.pass h1).1.1
  have clean : Reached x.h T x.p := by
    constructor
    · exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht2)
        (fun c => (0,0,c,x.p.2.2.2)) 0 x.p.2.2.1 0 (.top x.p.2.2.2) rfl
        (goodFinish _ _ _ _ third.1)
    · intro h3
      exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht1)
        (fun b => (0,b,x.p.2.2)) 0 x.p.2.1 (T.r3 x.h x.p).2.2 (.suffix x.p.2.2) rfl
        (goodFinish _ _ _ _ (second h3).1)
    · intro h3 h2
      exact Issue.clean_tree (v := x.v) (h := x.h) (l := .ht0)
        (fun a => (a,x.p.2)) 0 x.p.1 (T.r2 x.h x.p).2.2 (.branch x.p.2) rfl
        (goodFinish _ _ _ _ (first h3 h2).1)
    · intro h3 h2 h1
      change Clean x.h (.leaf x.p) (owner x.v x.r x.a x.p (T.r1 x.h x.p).2.2)
      unfold Clean owner
      rw [calls_bind,calls_pure,List.append_nil]
      exact goodFinish _ _ _ _ (ownerProof (T.r1 x.h x.p).2.2 z (near h3 h2 h1)).1
  have both := choice_pair (h := x.h) (v := x.v) (w := w) (p := x.p) (r := x.r)
    (a := x.a) (b := 2794000000) (b3 := 721000000) (b2 := 698000567)
    (b1 := 674000346) (b0 := 700000359)
    (nextReady x d w .ht2) (nextReady x d w .ht1) (nextReady x d w .ht0) third.2.1
    (fun t s inc => (lower .ht1 t s inc).2.1)
    (fun t s inc => (lower .ht0 t s inc).2.1)
    (fun t s inc => by
      obtain ⟨_,yes,no⟩ := ownerProof t s inc
      exact ⟨yes,fun bad => (no bad).1⟩) (by decide +kernel)
  have kept : ∀ f, T.outcome x.h x.p = .inl f →
      HasCounts (runPrefix x.h w f).1 ∧ BankFrom x.old (runPrefix x.h w f).1 := by
    intro f bad
    refine of_stages (T := T) (h := x.h) (p := x.p)
      (P := fun j => HasCounts (runPrefix x.h w j).1 ∧ BankFrom x.old (runPrefix x.h w j).1)
      ?_ ?_ ?_ ?_ bad
    · exact fun _ => third.2.2
    · exact fun h3 _ => (second h3).2.2
    · exact fun h3 h2 _ => (first h3 h2).2.2
    · intro h3 h2 h1 no
      exact ((ownerProof (T.r1 x.h x.p).2.2 z (near h3 h2 h1)).2.2 no).2
  exact ⟨⟨clean,⟨both.1,both.2,fun f e => (kept f e).1⟩,fun f e => (kept f e).2⟩,near⟩

theorem launchVisitFromParts {x : Paid} {d w : MachineState}
    (lower : ∀ (l : Layer) (y : ℕ) (u : MachineState), incoming x d w l y u →
      finished x.h (stop l) (addr (judgeIndex l) x.p) (start x.v (baseAt x.p l) y l) ∧
      Compare x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
        (nextReady x d w l) (allowance l) ∧ HasCounts (treeRun x.h u l).1 ∧
      BankFrom x.old (treeRun x.h u l).1)
    (ownerProof : ∀ (y : ℕ) (u : MachineState), nextReady x d w .ht0 y u →
      finished x.h ownerStop (.leaf x.p) (ownerStart x.v x.r x.a x.p y) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
        Succeeds image x.h u (700000359+1)) ∧
      ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
        Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
        HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1)) :
    let T := (program x.v).S x.r x.a
    Reached x.h T x.p ∧ ComparedVisit x.h w T x.p 2794000000 ∧
      ∀ f, T.outcome x.h x.p = .inl f → BankFrom x.old (runPrefix x.h w f).1 :=
  (launchVisitThroughOwner (x := x) (d := d) (w := w) lower ownerProof).1

#print axioms launchVisitThroughOwner
#print axioms launchVisitFromParts
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
