import SignLogCapBridge2752
import SignLogCapIssueCaller2752
import SignLogRetainedRefusal2752

/-! See SignLogRetainedIssue2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Issue (treeRun haltRun)
open CapIssue (Arrived SelectedAt KeptReady HaltResult packetKey)
open Uniform2752.SignRows (Stages)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Place)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

theorem arrivedTree (h : Hash) (s : MachineState) (l : Layer) :
    Arrived s h (treeRun h s l).1 :=
  CapIssue.stopped image h (stop l) CYCLE_LIMIT s

theorem arrivedRun (h : Hash) (s : MachineState) (f : Stage) :
    Arrived s h (runPrefix h s f).1 := by
  let u := (treeRun h s .ht2).1
  let v := (treeRun h u .ht1).1
  let z := (treeRun h v .ht0).1
  have one := arrivedTree h s .ht2
  have two := one.trans (arrivedTree h u .ht1)
  have three := two.trans (arrivedTree h v .ht0)
  have four : Arrived z h (haltRun h z).1 :=
    CapIssue.stopped image h (fun t => t.pc = 0x8ce8 ∨ t.pc = 0x136c) CYCLE_LIMIT z
  cases f with
  | third => exact one
  | second => exact two
  | first => exact three
  | owner => exact three.trans four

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

theorem Launch.successSelected {x : Paid} {d w : MachineState}
    (launch : Launch x d w) (paid : PaidKept x) :
    let T := (program x.v).S x.r x.a
    T.outcome x.h x.p = .inr () →
      ∃ y, Arrived w x.h y ∧ SelectedAt x.entry x.h x.m (packetKey x.h x.roots) x.n y := by
  intro T ok
  let u := (treeRun x.h w .ht2).1
  let v := (treeRun x.h u .ht1).1
  let z := (treeRun x.h v .ht0).1
  have third := lowerBodyBank (l := .ht2) (y := 0) (u := w) launch ⟨rfl,rfl⟩
  have top (h3 : (T.r3 x.h x.p).2.1 = true) :
      nextReady x d w .ht2 (T.r3 x.h x.p).2.2 u :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := w) (fun c => (0,0,c,x.p.2.2.2))
      0 x.p.2.2.1 .ht2 0 third.2.1.pass h3).1.1
  have second (h3 : (T.r3 x.h x.p).2.1 = true) :=
    lowerBodyBank (l := .ht1) (y := (T.r3 x.h x.p).2.2) (u := u) launch (top h3)
  have mid (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :
      nextReady x d w .ht1 (T.r2 x.h x.p).2.2 v :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u) (fun b => (0,b,x.p.2.2))
      0 x.p.2.1 .ht1 (T.r3 x.h x.p).2.2 (second h3).2.1.pass h2).1.1
  have first (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true) :=
    lowerBodyBank (l := .ht0) (y := (T.r2 x.h x.p).2.2) (u := v) launch (mid h3 h2)
  have near (h3 : (T.r3 x.h x.p).2.1 = true) (h2 : (T.r2 x.h x.p).2.1 = true)
      (h1 : (T.r1 x.h x.p).2.1 = true) :
      nextReady x d w .ht0 (T.r1 x.h x.p).2.2 z :=
    (Issue.Pass.transfer (v := x.v) (h := x.h) (w := v) (fun a => (a,x.p.2))
      0 x.p.1 .ht0 (T.r2 x.h x.p).2.2 (first h3 h2).2.1.pass h1).1.1
  obtain ⟨h3,h2,h1,ownerHit⟩ := successStages ok
  obtain ⟨i,reached,selected⟩ := launch.ownerSelected paid (near h3 h2 h1) ownerHit
  have pre : Arrived w x.h z := arrivedRun x.h w .first
  exact ⟨i,pre.trans reached,selected⟩

theorem Launch.successPath {x : Paid} {d w : MachineState}
    (launch : Launch x d w) (paid : PaidKept x) :
    let T := (program x.v).S x.r x.a
    T.outcome x.h x.p = .inr () →
      Issued.Path x.h image True (HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n) w := by
  intro T ok
  obtain ⟨i,pre,selected⟩ := launch.successSelected paid ok
  exact pre.continueWith (CapIssue.selected_path i selected (.next rfl))

theorem PaidKept.issuePath {x : Paid} (paid : PaidKept x) :
    Issued.Path x.h image True (fun s =>
      KeptReady x.entry x.tree x.h (Signer.TopTokens.mark x.roots) (x.i+1) (x.j+1) s ∨
      HaltResult x.entry x.h x.m (packetKey x.h x.roots) x.n s) x.t := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ :=
    LogCap.BootProof.physicalLaunchGoal x paid.bankFrom.small
  refine .steps steps ?_
  let T := (program x.v).S x.r x.a
  cases out : T.outcome x.h x.p with
  | inr unit =>
    cases unit
    exact (launch.successPath paid out).bind fun _ good => .next (.inr good)
  | inl f =>
    obtain ⟨_,⟨_,agree,counts⟩,bank⟩ := launchVisitFrom launch
    have keep := paid.bankFrom.move (bank f out).kept
    have back := LogCap.retryIssued x.scan launch.request agree out (counts f out) keep
    exact (arrivedRun x.h w f).continueWith (back.bind fun _ again => .next (.inl again))

#print axioms arrivedTree
#print axioms arrivedRun
#print axioms successStages
#print axioms Launch.successSelected
#print axioms Launch.successPath
#print axioms PaidKept.issuePath
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
