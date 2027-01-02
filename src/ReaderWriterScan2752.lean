import ReaderWriterRoute2752
import ReaderWriterMiss2752
import SignLogCapIssueCaller2752
import SignLogCapIssueExecute2752
import SignLogCapInstalled2752

/-! Follow a successful halt back to the winning physical payment. The paid
supplier keeps the failed stage or the selected witness. See R9aWriter2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogCap
open Alias29.Contest
open SignerLog.Scan (failedStage)
open SignerLog.History (im)
open SignerLog.Reader (Plan)
open Uniform2752.GiveUp.Phys (selectPhys)
open Signer.Scan (reply Paying)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

namespace Writer
variable {z s t tree T : MachineState} {h : Hash} {a : Plan}
    {fs : Uniform2752.Loop.History Place} {i j : ℕ}

theorem reached (path : Issued.Path h im False (Issued.Halt im) z) :
    ∃ v, Arrived z h v ∧ Issued.Halt im v := by
  induction path with
  | next halt => exact ⟨_,.next rfl,halt⟩
  | steps step _ ih =>
    obtain ⟨v,arr,halt⟩ := ih
    exact ⟨v,.steps step arr,halt⟩
  | hash op _ ih =>
    obtain ⟨v,arr,halt⟩ := ih
    exact ⟨v,.hash op arr,halt⟩
  | miss bad | fault bad | stop bad => exact bad.elim

theorem evaluated {n : ℕ} (ok : (evalWithAnswerFn h (execute im n z)).exit = .success) :
    let v := (evalWithAnswerFn h (execute im n z)).state
    Arrived z h v ∧ Issued.Halt im v := by
  obtain ⟨v,arr,halt⟩ := reached (path_of_success ok)
  have path : Issued.Path h im False (fun u => u = v) z := arr
  have same := (path.sound (P := fun u => u = v)
    (fun u eq => ⟨eq ▸ halt,eq⟩) n).1 ok
  dsimp only
  rw [same]
  exact ⟨arr,halt⟩

theorem live_cut {ready : Index} (arr : Arrived z h s) (run : Arrived z h T)
    (halt : Issued.Halt im T) (cut : Cut ready i j s) : ready i j s := by
  rcases cut with live|closed
  · exact live
  have rej : Issued.Path h im True (fun _ => False) s := rejectPath closed.2
  exact ((arr.peel run halt).halt_post halt rej fun _ e => e.elim).elim

def Payments (z tree T : MachineState) (h : Hash) (a : Plan)
    (output : ℕ → Place → Prop) : Prop :=
  ∀ i j fs s, Arrived z h s → ScanAt z tree h a.mark fs i j s →
    ∀ p, selectPhys a.mark fs (a.word i) = some p →
    ∀ u, Paying s u i (a.word i) p → ∀ n c, Steps im (reply s (a.word i)) n c u →
      c ≤ 413 → Arrived u h T →
      (∃ v row, Arrived u h v ∧ Back z tree h a.mark fs i j p row v ∧
        v.getReg .x10 = 0 ∧ a.failed i (failedStage row)) ∨ output i p

def Selected (a : Plan) (output : ℕ → Place → Prop) : Prop :=
  ∃ i j fs p, Active i j ∧ a.Past i j fs ∧
    selectPhys a.mark fs (a.word i) = some p ∧ output i p

variable {output : ℕ → Place → Prop}

theorem follow_scan (run : Arrived z h T) (halt : Issued.Halt im T)
    (words : ∀ u, a.word u = h (SaltWire.index z h u))
    (paid : Payments z tree T h a output)
    (fuel : ℕ) (bound : i + fuel = 2^25)
    (arr : Arrived z h s) (scan : ScanAt z tree h a.mark fs i j s)
    (past : a.Past i j fs) : Selected a output := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.live
    unfold Active at live
    omega
  | succ fuel ih =>
    obtain ⟨n,c,u,step,cap,route⟩ := dispatch_exact scan
    have here := arr.scan scan step
    rw [← words i] at step route
    rcases route with ⟨miss,cut⟩|⟨p,sel,pay⟩
    · have next := live_cut here run halt cut
      exact ih (by omega) here next (past.skip miss)
    rcases paid i j fs s arr scan p sel u pay n c step cap (here.peel run halt) with
      ⟨v,row,visit,back,zero,bad⟩|done
    · obtain ⟨e,again,cut⟩ := back.zero_reaches_exact LogCap.installed zero
      have atE := (here.trans visit).trans again
      have next := live_cut atE run halt cut
      exact ih (by omega) atE next (past.retry sel bad)
    exact ⟨i,j,fs,p,scan.live,past,sel,done⟩

theorem from_start (run : Arrived z h T) (halt : Issued.Halt im T)
    (words : ∀ u, a.word u = h (SaltWire.index z h u))
    (paid : Payments z tree T h a output) (arr : Arrived z h s)
    (ready : Ready z tree h a.mark 0 0 s) : Selected a output := by
  obtain ⟨fs,scan⟩ := ready
  have nil : fs = [] := List.length_eq_zero_iff.mp scan.length
  subst fs
  exact follow_scan run halt words paid (2^25) rfl arr scan a.start

#print axioms reached
#print axioms evaluated
#print axioms live_cut
#print axioms follow_scan
#print axioms from_start
end Writer
end Alias29.U2752.SignerLog.CapIssue
