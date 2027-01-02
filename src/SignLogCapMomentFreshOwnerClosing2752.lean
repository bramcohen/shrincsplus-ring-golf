import SignLogCapMomentFreshScanQuiet2752
import SignLogCapOwnerClose2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue.Opening
  (SelectedReturn selected_segment log_layout tail_code reject_post)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {D : Finset Query} (sk : SecretKey)
variable (tree : Sample D → MachineState) (mark : Sample D → Mark)

theorem runBlocks_scan_of_ready {x : Sample D} {n i j : ℕ} {fs : History Place}
    (op : runOpen sub sk x n)
    (ready : LogCap.ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x) fs i j (runState sub sk x n)) :
    runBlocks sub sk x (n + 13) = runBlocks sub sk x n + 1 := by
  have one : (evalWithAnswerFn (hashOf x) (execute SignerLog.image 13 (runState sub sk x n))).compressions = 1 := by
    rw [show 13 = 0 + 1 + 12 by decide, (LogCap.call ready).execute (hashOf x) 0] <;> rfl
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ n _ 13 op]
  change runBlocks sub sk x n +
    (evalWithAnswerFn (hashOf x) (execute SignerLog.image 13 (runState sub sk x n))).compressions = _
  rw [one]

theorem runBlocks_eq_of_zero_segment {x : Sample D} {t n budget : ℕ}
    (op : runOpen sub sk x t) (later : t ≤ n)
    (tail : FixedSegment SignerLog.image (hashOf x) (fun _ => False) (runState sub sk x t) 0 budget) :
    runBlocks sub sk x n = runBlocks sub sk x t := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le later
  have zero := Nat.le_zero.mp (FixedSegment.sound tail fuel).1
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ t _ fuel op]
  change runBlocks sub sk x t +
    (evalWithAnswerFn (hashOf x) (execute SignerLog.image fuel (runState sub sk x t))).compressions = _
  rw [zero, Nat.add_zero]

theorem closing_fee_of_frozen_blocks {x : Sample D} {i t : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i x = some j) (fit : t ≤ CYCLE_LIMIT)
    (quiet : QuietBefore sk tree mark i j x t)
    (frozen : ∀ n, t ≤ n → runBlocks sub sk x n = runBlocks sub sk x t) :
    ClosingFee sk tree mark i x t 0 := by
  have all : PaidQuiet sk tree mark i j x CYCLE_LIMIT := by
    intro n after _ inside op ready
    by_cases early : n < t
    · exact quiet n after early inside op ready
    · have later := Nat.le_of_not_gt early
      have plus : runBlocks sub sk x (n + 13) = runBlocks sub sk x n + 1 := by
        rcases ready with ⟨_, left⟩ | ⟨_, right⟩
        · exact runBlocks_scan_of_ready sk tree mark op left
        · exact runBlocks_scan_of_ready sk tree mark op right
      rw [frozen (n + 13) (by omega), frozen n later] at plus
      omega
  exact closingFee_of_quiet sk tree mark live all (by rw [frozen CYCLE_LIMIT fit, Nat.add_zero])

theorem closing_fee_of_selected_return {x : Sample D} {i t : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i x = some j) (fit : t ≤ CYCLE_LIMIT)
    (op : runOpen sub sk x t) (quiet : QuietBefore sk tree mark i j x t)
    (selected : SelectedReturn (runState sub sk x t)) : ClosingFee sk tree mark i x t 0 := by
  obtain ⟨_, _, _, _, back, count, ready⟩ := selected
  have tail : FixedSegment SignerLog.image (hashOf x) (fun _ => False) (runState sub sk x t) 0 84945 :=
    selected_segment log_layout tail_code
      (reject_post (LogCap.reject LogCap.installed.exit (hashOf x))) back count ready
  exact closing_fee_of_frozen_blocks sk tree mark live fit quiet
    (fun _ later => runBlocks_eq_of_zero_segment sk op later tail)

def installedPass (lower : ℕ → Test) (k : ℕ) : Test :=
  fun n e => if k = 3 then SelectedReturn e.state else lower k n e

theorem closing_fee_of_installed_owner (lower : ℕ → Test) (m : Message) (g : D → BitVec 256)
    {i : ℕ} {j : Level} (live : liveAt sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen sub sk (m, g) CYCLE_LIMIT)
    (passed : ∀ k < 4, succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) k g) :
    ClosingFee sk tree mark i (m, g)
      (endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
        installedAbort (installedPass lower) 4 g) 154 := by
  let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
  let scan := scanTime sk tree mark m i
  let t := endAt exec scan installedAbort (installedPass lower) 4 g
  have ok := passed 3 (by decide)
  have selected : SelectedReturn (runState sub sk (m, g) t) := by
    have at_pass : installedPass lower 3 t (exec g t) := ok.1
    simpa only [installedPass, if_pos rfl] using at_pass
  have op : runOpen sub sk (m, g) t := by
    by_contra closed
    exact ok.2 (Or.inr (Or.inl closed))
  have quiet : QuietBefore sk tree mark i j (m, g) t :=
    quiet_of_reached_stop sk tree mark m g installedAbort (installedPass lower) live terminal
      (fun _ _ pc => Or.inr pc) 3 (fun k before => passed k (by omega))
  have fit : t ≤ CYCLE_LIMIT := endAt_le_limit exec scan installedAbort (installedPass lower) 4 g
  obtain ⟨fee, stopped⟩ := closing_fee_of_selected_return sk tree mark live fit op quiet selected
  exact ⟨fee.trans (by omega), stopped⟩

#print axioms runBlocks_scan_of_ready
#print axioms runBlocks_eq_of_zero_segment
#print axioms closing_fee_of_frozen_blocks
#print axioms closing_fee_of_selected_return
#print axioms closing_fee_of_installed_owner
end
end Alias29.U2752.LogCap.Price.FreshStageStops
