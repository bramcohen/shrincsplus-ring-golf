import SignLogTargetMatch2752
import SignLogStoppedLink2752

/-! See docs/reduction/SignLogIssue2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.SignRows (AddressStages Stages)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Issue

def haltRun (h : Hash) (s : MachineState) :=
  evalWithAnswerFn h (selfRunUntil image (fun t => t.pc = 0x8ce8 ∨ t.pc = 0x136c)
    CYCLE_LIMIT s)

def treeRun (h : Hash) (s : MachineState) (l : Layer) :=
  evalWithAnswerFn h (selfRunUntil image (stop l) CYCLE_LIMIT s)

def chain (h : Hash) (s : MachineState) : MachineState × ℕ :=
  let x := treeRun h s .ht2
  let y := treeRun h x.1 .ht1
  let z := treeRun h y.1 .ht0
  let t := haltRun h z.1
  (t.1, x.2.steps + y.2.steps + z.2.steps + t.2.steps)

variable {h : Hash} {s t v : MachineState} {sk : SecretKey} {m : Message}
  {p : Place} {r : Salt} {a : BitVec 256} {b : ℕ}

theorem tree_link (h : Hash) (s : MachineState) (l : Layer) :
    ExitLink image h s (treeRun h s l).1 (treeRun h s l).2.steps :=
  stopped_link image h (stop l) CYCLE_LIMIT s

theorem halt_link (h : Hash) (s : MachineState) :
    ExitLink image h s (haltRun h s).1 (haltRun h s).2.steps :=
  stopped_link image h (fun t => t.pc = 0x8ce8 ∨ t.pc = 0x136c) CYCLE_LIMIT s

theorem chain_link (h : Hash) (s : MachineState) :
    ExitLink image h s (chain h s).1 (chain h s).2 :=
  (((tree_link h s .ht2).trans (tree_link h _ .ht1)).trans (tree_link h _ .ht0)).trans
    (halt_link h _)

structure SameHalt (s t : MachineState) : Prop where
  op : fetch image s = fetch image t
  mode : s.getReg .x5 = t.getReg .x5
  code : s.getReg .x10 = t.getReg .x10

theorem SameHalt.issued_eq (w : SameHalt s t) : issued s = issued t := by
  unfold issued
  rw [w.op, w.mode, w.code]

theorem succeeds (ok : issued s = true) : Succeeds image h s 1 := by
  unfold issued at ok
  split at ok
  next op =>
    obtain ⟨mode,code⟩ := of_decide_eq_true ok
    intro fuel hf
    rw [show fuel = fuel - 1 + 1 by omega, execute_halt _ op mode, if_pos code,
      evalWithAnswerFn_pure]
  · contradiction

theorem owner_issue {target : ℕ}
    (hit : (evalWithAnswerFn h (owner v r a p target)).2 = some ()) :
    issued (haltRun h (ownerStart v r a p target)).1 = true := by
  unfold owner at hit
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hit
  change (if issued (haltRun h (ownerStart v r a p target)).1 then some () else none) =
    some () at hit
  split at hit
  · assumption
  · contradiction

theorem flags (T : Stages ℕ Unit) (hit : T.outcome h p = .inr ()) :
    (T.r3 h p).2.1 = true ∧ (T.r2 h p).2.1 = true ∧ (T.r1 h p).2.1 = true ∧
      (T.r0 h p).2 = some () := by
  unfold Stages.outcome at hit
  split at hit
  · refine ⟨by assumption, ?_⟩
    split at hit
    · refine ⟨by assumption, ?_⟩
      split at hit
      · refine ⟨by assumption, ?_⟩
        cases e : (T.r0 h p).2 with
        | none => rw [e] at hit; contradiction
        | some u => cases u; rfl
      · contradiction
    · contradiction
  · contradiction

def Agreement (h : Hash) (s v : MachineState) (r : Salt) (a : BitVec 256)
    (p : Place) (b : ℕ) : Prop :=
  let T := (program v).S r a
  (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 = true →
    SameHalt (chain h s).1 (haltRun h (ownerStart v r a p (T.r1 h p).2.2)).1 ∧
      (chain h s).2 + 1 ≤ b

theorem from_ht2 (front : Started sk m h v)
    (clean : Reached h ((program v).S r a) p) (compare : Agreement h s v r a p b)
    (hit : evalWithAnswerFn h (visit sk m r a p) = .inr ()) :
    Succeeds image h s b := by
  rw [front.visit_eq clean, AddressStages.visit, Stages.compose_eval] at hit
  obtain ⟨x,y,z,ok⟩ := flags _ hit
  obtain ⟨same,limit⟩ := compare x y z
  apply (chain_link h s).success _ limit
  apply succeeds
  rw [same.issued_eq]
  exact owner_issue (v := v) (r := r) (a := a) (p := p) ok

end Issue
end
end Alias29.U2752.SignerLog.Scan.TargetStages
