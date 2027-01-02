import SignLogCapMomentFreshStageReports2752
import SignLogCapMomentClosing2752
import SignLogCapMomentReach2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open SignerLog.Refusal (Row)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {D : Finset Query} (sk : SecretKey)
variable (tree : Sample D → MachineState) (mark : Sample D → Mark)
variable (m : Message) (i : ℕ) (lower : ℕ → Test)

theorem ready_at_first_stop_of_back {j : Level} {g : D → BitVec 256}
    {fs : History Place} {p : Place} {row : Row} {k r : ℕ}
    (phase_start : endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) k g ≤ r)
    (report_before : r ≤ endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) (k + 1) g)
    (report_open : runOpen sub sk (m, g) r)
    (report : LogCap.Back (entryOf sub sk ((m, g) : Sample D)) (tree (m, g)) (hashOf (m, g))
      (mark (m, g)) fs i j.val p row (runState sub sk (m, g) r))
    (status : (runState sub sk (m, g) r).getReg .x10 = 0 ∨ (runState sub sk (m, g) r).getReg .x10 = 4) :
    let t := endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) (k + 1) g
    runOpen sub sk (m, g) t → (runState sub sk (m, g) t).pc = 0x1238 →
      readyOf sub sk tree mark (m, g) (i + 1) (j.val + 1) (runState sub sk (m, g) t) := by
  let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
  let scan := scanTime sk tree mark m i
  let x : Sample D := (m, g)
  let t := endAt exec scan installedAbort (installedPass lower) (k + 1) g
  change runOpen sub sk x t → (runState sub sk x t).pc = 0x1238 → _
  intro op pc
  obtain ⟨scan_open, added⟩ := scan_execution_of_pc sk op pc
  have growth : runBlocks sub sk x r < runBlocks sub sk x (t + 13) := by
    rw [added]
    exact Nat.lt_succ_of_le (runBlocks_mono sub sk x report_before)
  have returns := report.exit LogCap.installed status
  obtain ⟨d, fee, outcome⟩ := FixedSegment.reach_after (image := SignerLog.image)
    (h := hashOf x) (z := entryOf sub sk x) (n := r) report_open returns
  let u := r + d
  have after_report : r ≤ u := Nat.le_add_right _ _
  have cheap : runBlocks sub sk x u ≤ runBlocks sub sk x r := by
    change runBlocks sub sk x u ≤ runBlocks sub sk x r + 0 at fee
    simpa only [Nat.add_zero] using fee
  change (runOpen sub sk x u ∧ LogCap.Cut (readyOf sub sk tree mark x) (i + 1) (j.val + 1)
      (runState sub sk x u)) ∨ ¬ runOpen sub sk x u at outcome
  rcases outcome with ⟨open_u, ready | ⟨_, reject⟩⟩ | closed
  · have ready_pc : (runState sub sk x u).pc = 0x1238 := by
      obtain ⟨_, endpoint⟩ := ready
      exact endpoint.pc
    have t_le : t ≤ u := by
      by_contra! early
      have at_start : endAt exec scan installedAbort (installedPass lower) k g ≤ u :=
        phase_start.trans after_report
      exact Chain.firstAfter_min exec at_start early (Or.inl (Or.inr (Or.inr ready_pc)))
    have u_le : u ≤ t := by
      by_contra! late
      by_cases far : t + 13 ≤ u
      · exact (not_lt_of_ge ((runBlocks_mono sub sk x far).trans cheap)) growth
      · exact scan_pc_ne_before sk op pc late (by omega) ready_pc
    rw [le_antisymm t_le u_le]
    exact ready
  · have upper : runBlocks sub sk x (t + 13) ≤ runBlocks sub sk x u := by
      by_cases after : u ≤ t + 13
      · exact (runBlocks_eq_at_reject sk x open_u reject after).le
      · exact runBlocks_mono sub sk x (by omega)
    exact False.elim ((not_lt_of_ge (upper.trans cheap)) growth)
  · by_cases after : u ≤ t + 13
    · exact False.elim (closed (runOpen_down sk after scan_open))
    · have bound := (runBlocks_mono sub sk x (show t + 13 ≤ u by omega)).trans cheap
      exact False.elim ((not_lt_of_ge bound) growth)

#print axioms ready_at_first_stop_of_back
end
end Alias29.U2752.LogCap.Price.FreshStageStops
