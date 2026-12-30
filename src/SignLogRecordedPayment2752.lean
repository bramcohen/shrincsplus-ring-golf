import SignLogRecordedTrace2752
import SignLogTargetMatch2752

/-! See SignLogRecordedScan2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap (tailEntry VisitProgram answer saltAt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit startup program)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {tree z s T : MachineState} {i j : Nat} {fs : History Place}

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept launchVisitFrom arrivedRun)
open Uniform2752.SignRows (AddressStages Stages)

def Payment (x : Scan.TargetStages.Retry.A5.Paid) (u : MachineState) : Prop :=
  let out := evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p)
  (∃ f, out = Sum.inl f ∧ ScanKept x.entry x.tree x.h (Signer.TopTokens.mark x.roots)
    ((x.p,f)::x.fs) (x.i+1) (x.j+1) u) ∨
  (out = Sum.inr () ∧ SelectedAt x.entry x.h x.m (packetKey x.h x.roots) x.n u)

theorem paidPath {x : Scan.TargetStages.Retry.A5.Paid} (kept : PaidKept x) :
    Issued.Path x.h im True (Payment x) x.t := by
  obtain ⟨d,w,n,c,steps,_,_,launch⟩ :=
    LogCap.BootProof.physicalLaunchGoal x kept.bankFrom.small
  refine .steps steps ?_
  let M := (program x.v).S x.r x.a
  obtain ⟨clean,⟨_,agree,counts⟩,bank⟩ := launchVisitFrom launch
  have same : evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = M.outcome x.h x.p := by
    rw [x.started.visit_eq clean,AddressStages.visit,Stages.compose_eval]
  cases out : M.outcome x.h x.p with
  | inl f =>
    have saved := kept.bankFrom.move (bank f out).kept
    have back := LogCap.retryRecorded x.scan launch.request agree out (counts f out) saved
    apply (arrivedRun x.h w f).continueWith
    exact back.bind fun _ again => .next (.inl ⟨f,same.trans out,again⟩)
  | inr val =>
    cases val
    obtain ⟨y,pre,selected⟩ := launch.successSelected kept out
    exact pre.continueWith (.next (.inr ⟨same.trans out,selected⟩))

#print axioms Payment

#print axioms paidPath
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
