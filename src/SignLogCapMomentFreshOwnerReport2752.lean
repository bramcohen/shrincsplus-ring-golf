import SignLogCapMomentFreshLowerReports2752
import SignLogCapMomentKeyedWitness2752
import Uniform2752CertificateOwnerWalk
import ExecuteUnfinished

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {D : Finset Query} (sk : SecretKey)

theorem installed_run_terminal (x : Sample D) : ¬ runOpen sub sk x CYCLE_LIMIT := by
  intro opened
  have termination : sub.Termination := by
    rw [SignerLog.sub_eq]
    exact OwnerWalk.installed_walk_termination
  have bound := termination (hashOf x) .sign (sk, x.1)
  unfold Submission.run at bound
  rw [evalWithAnswerFn_bind] at bound
  simp only [evalWithAnswerFn_pure] at bound
  have cost := execute_unfinished_steps_le (sub.image .sign) (hashOf x) CYCLE_LIMIT
    (entryOf sub sk x) opened
  exact (not_lt_of_ge cost) bound

theorem installed_walk_at_keyed_top (x : Sample D) (i j : ℕ) :
    OwnerStart.Walk (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x) i j := by
  have walk := OwnerWalk.installed_owner_walk (hashOf x) (sk, x.1)
  have top := (witness_at_tree0_mark0 sk x walk).1
  exact walk (treeK sk x) (markK sk x) top i j

theorem evaluated_owner_report {x : Sample D} {i n : ℕ} {j : Level}
    {fs : History Place} {p : Place}
    (source : OwnerStart.Source (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x)
      fs i j.val p (runState sub sk x n)) (op : runOpen sub sk x n) :
    ∃ r, n ≤ r ∧ runBlocks sub sk x r ≤ runBlocks sub sk x n + 2746229 ∧
      (¬ runOpen sub sk x r ∨ runOpen sub sk x r ∧
        OwnerStart.Returned (entryOf sub sk x) (treeK sk x) (hashOf x) (markK sk x)
          fs i j.val p (runState sub sk x r)) := by
  have input := source
  obtain ⟨_, _, _, scan, _, _, _, ring, table⟩ := input
  have front := OwnerStart.physical_tight scan ring table
  have walk := installed_walk_at_keyed_top sk x i j.val
  have run := front.bind (b' := 1938936) (o' := 655300207)
    (fun t start => walk fs p (runState sub sk x n) t source start)
  obtain ⟨steps, fee, returned | closed⟩ := FixedSegment.reach_after (image := SignerLog.image)
    (h := hashOf x) (z := entryOf sub sk x) (n := n) op run
  · exact ⟨n + steps, Nat.le_add_right _ _, fee, .inr returned⟩
  · exact ⟨n + steps, Nat.le_add_right _ _, fee, .inl closed⟩

theorem ready_at_first_stop_of_owner_miss (m : Message) (i : ℕ) (lower : ℕ → Test)
    {j : Level} {g : D → BitVec 256} {fs : History Place} {p : Place} {r : ℕ}
    (phase_start : endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk (treeK sk) (markK sk) m i)
      installedAbort (installedPass lower) 3 g ≤ r)
    (report_before : r ≤ endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk (treeK sk) (markK sk) m i)
      installedAbort (installedPass lower) 4 g)
    (report_open : runOpen sub sk (m, g) r)
    (report : OwnerStart.Returned (entryOf sub sk ((m, g) : Sample D)) (treeK sk (m, g))
      (hashOf (m, g)) (markK sk (m, g)) fs i j.val p (runState sub sk (m, g) r))
    (miss : ¬ SelectedReturn (runState sub sk (m, g) r)) :
    let t := endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk (treeK sk) (markK sk) m i)
      installedAbort (installedPass lower) 4 g
    runOpen sub sk (m, g) t → (runState sub sk (m, g) t).pc = 0x1238 →
      readyOf sub sk (treeK sk) (markK sk) (m, g) (i + 1) (j.val + 1) (runState sub sk (m, g) t) := by
  obtain ⟨retry, pc, stack, status⟩ := report.resolve_left miss
  exact ready_at_first_stop_of_back sk (treeK sk) (markK sk) m i lower phase_start report_before report_open
    (retry.back pc stack) status

#print axioms installed_run_terminal
#print axioms installed_walk_at_keyed_top
#print axioms evaluated_owner_report
#print axioms ready_at_first_stop_of_owner_miss
end
end Alias29.U2752.LogCap.Price.FreshStageStops
