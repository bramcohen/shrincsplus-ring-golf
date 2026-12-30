import SignLogRetainedIssue2752
import SignLogCapIssueUnique2752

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

theorem bindArrived {P Q : MachineState → Prop}
    (path : Issued.Path h im True P s)
    (finish : ∀ t, Arrived s h t → P t → Issued.Path h im True Q t) :
    Issued.Path h im True Q s := by
  induction path with
  | next hp => exact finish _ (.next rfl) hp
  | steps run _ ih => exact .steps run (ih fun t pre => finish t (.steps run pre))
  | hash op _ ih => exact .hash op (ih fun t pre => finish t (.hash op pre))
  | miss a op => exact .miss a op
  | fault a op ne bad => exact .fault a op ne bad
  | stop a op noHash noHalt => exact .stop a op noHash noHalt

inductive Trace (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram) :
    Nat → Nat → History Place → Prop where
  | start : Trace z h tag V 0 0 []
  | skip {i j : Nat} {fs : History Place} (past : Trace z h tag V i j fs)
      (miss : selectPhys tag fs (answer z h i) = none) :
      Trace z h tag V (i+1) j fs
  | retry {i j : Nat} {fs : History Place} {p : Place} {f : Stage}
      (past : Trace z h tag V i j fs)
      (sel : selectPhys tag fs (answer z h i) = some p)
      (bad : evalWithAnswerFn h (V (saltAt z h i) (answer z h i) p) = Sum.inl f) :
      Trace z h tag V (i+1) (j+1) ((p,f)::fs)

def SelectionAt (sk : SecretKey) (m : Message) (h : Hash) (roots : Node × Node)
    (tree T : MachineState) : Prop :=
  let z := tailEntry sk m
  let tag := Signer.TopTokens.mark roots
  ∃ i j fs p s y, Trace z h tag (visit sk m) i j fs ∧ ScanKept z tree h tag fs i j s ∧
    Arrived z h s ∧ selectPhys tag fs (answer z h i) = some p ∧
    evalWithAnswerFn h (visit sk m (saltAt z h i) (answer z h i) p) = Sum.inr () ∧
    Arrived z h y ∧ SelectedAt z h m (packetKey h roots) (2^25-(i+1)) y ∧
    HaltResult z h m (packetKey h roots) (2^25-(i+1)) T

def Selection (sk : SecretKey) (m : Message) (h : Hash) (roots : Node × Node)
    (T : MachineState) : Prop :=
  ∃ tree, LogCap.BootProof.Returned sk m h roots tree ∧ SelectionAt sk m h roots tree T

theorem SelectionAt.halt (out : SelectionAt sk m h roots tree T) : Issued.Halt im T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := out
  exact last.1

#print axioms SelectionAt
#print axioms Selection

#print axioms bindArrived
#print axioms SelectionAt.halt
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
