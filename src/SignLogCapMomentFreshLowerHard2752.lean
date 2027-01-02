import SignLogCapMomentFreshOwnerReport2752
import SignAttachedResult

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Signer.Scan.Attached (Layer treePC)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def lowerPhase : Layer → ℕ
  | .ht2 => 0
  | .ht1 => 1
  | .ht0 => 2

def lowerHandoffPass : ℕ → Test
  | 0 => fun _ e => e.state.pc = treePC .ht1
  | 1 => fun _ e => e.state.pc = treePC .ht0
  | 2 => fun _ e => e.state.pc = 0x69cc
  | _ => fun _ _ => False

def lowerHardCap : Layer → ℕ
  | .ht2 => 2100739
  | .ht1 => 2210765
  | .ht0 => 1870411

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
variable (mark : Sample D → Mark)

theorem lower_hard_of_request {m : Message} {g : D → BitVec 256} {i n : ℕ} {j : Level} {l : Layer}
    {fs : History Place} {p : Place} {old decoded : MachineState}
    (scan : LogCap.ScanAt (entryOf sub sk ((m, g) : Sample D)) (tree (m, g)) (hashOf (m, g))
      (mark (m, g)) fs i j.val old)
    (selected : Uniform2752.GiveUp.Phys.selectPhys (mark (m, g)) fs
      (hashOf (m, g) (SaltWire.index (entryOf sub sk ((m, g) : Sample D)) (hashOf (m, g)) i)) = some p)
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j.val+1)) l (runState sub sk (m, g) n))
    (table : LogCap.Tables (runState sub sk (m, g) n)) (op : runOpen sub sk (m, g) n)
    (start : endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk tree mark m i)
      installedAbort (installedPass lowerHandoffPass) (lowerPhase l) g ≤ n)
    (same_fee : runBlocks sub sk (m, g) n = runBlocks sub sk (m, g)
      (endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk tree mark m i)
        installedAbort (installedPass lowerHandoffPass) (lowerPhase l) g)) :
    let exec := fun (h : D → BitVec 256) (a : ℕ) => runAt sub sk (m, h) a
    let scan_start := scanTime sk tree mark m i
    let ends := endAt exec scan_start installedAbort (installedPass lowerHandoffPass)
    runBlocks sub sk (m, g) (ends (lowerPhase l + 1) g) - runBlocks sub sk (m, g) (ends (lowerPhase l) g)
      ≤ lowerHardCap l := by
  let x : Sample D := (m, g)
  let exec := fun (h : D → BitVec 256) (a : ℕ) => runAt sub sk (m, h) a
  let scan_start := scanTime sk tree mark m i
  let pass := installedPass lowerHandoffPass
  let ends := endAt exec scan_start installedAbort pass
  let phase := lowerPhase l
  let finish := ends (phase + 1) g
  have cap : (LogCap.rowCost l).1 ≤ lowerHardCap l := by cases l <;> decide
  have price_stop (a : ℕ) (later : n ≤ a) (hit : stopAt installedAbort pass phase a (exec g a))
      (price : runBlocks sub sk x a ≤ runBlocks sub sk x n + (LogCap.rowCost l).1) :
      runBlocks sub sk x finish ≤ runBlocks sub sk x n + (LogCap.rowCost l).1 := by
    have earlier : finish ≤ a := by
      by_contra! late
      exact Chain.firstAfter_min exec (start.trans later) late hit
    exact (runBlocks_mono sub sk x earlier).trans price
  suffices price : runBlocks sub sk x finish ≤ runBlocks sub sk x n + (LogCap.rowCost l).1 by
    change runBlocks sub sk x finish - runBlocks sub sk x (ends phase g) ≤ lowerHardCap l
    rw [← same_fee]
    omega
  obtain ⟨r, later, report_fee, closed | ⟨report_open, report, report_table⟩⟩ :=
    evaluated_lower_report sk tree mark scan selected req table op
  · exact price_stop r later (Or.inl (Or.inr (Or.inl closed))) report_fee
  by_cases success : (runState sub sk x r).getReg .x10 = 1
  · obtain ⟨t, rt, _, at_fee, following, _⟩ := evaluated_lower_handoff sk req report report_table report_open success
    have passed : pass phase t (exec g t) := by
      cases l
      · exact following.pc
      · exact following.pc
      · exact following.pc
    exact price_stop t (later.trans rt) (Or.inr passed) (at_fee.le.trans report_fee)
  · have tail := (LogCap.lower_back scan req report report_table).exit LogCap.installed
      (report.tag.resolve_left success)
    obtain ⟨d, after_fee, reached⟩ := FixedSegment.reach_after (image := SignerLog.image)
      (h := hashOf x) (z := entryOf sub sk x) (n := r) report_open tail
    let t := r + d
    have rt : r ≤ t := Nat.le_add_right _ _
    change runBlocks sub sk x t ≤ runBlocks sub sk x r + 0 at after_fee
    have cheap : runBlocks sub sk x t ≤ runBlocks sub sk x r := by
      simpa only [Nat.add_zero] using after_fee
    have fee : runBlocks sub sk x t ≤ runBlocks sub sk x n + (LogCap.rowCost l).1 :=
      cheap.trans report_fee
    change (runOpen sub sk x t ∧ LogCap.Cut (readyOf sub sk tree mark x) (i + 1) (j.val + 1)
      (runState sub sk x t)) ∨ ¬ runOpen sub sk x t at reached
    rcases reached with ⟨open_t, ready | ⟨_, reject⟩⟩ | closed
    · obtain ⟨_, at_ready⟩ := ready
      exact price_stop t (later.trans rt) (Or.inl (Or.inr (Or.inr at_ready.pc))) fee
    · have to_limit : runBlocks sub sk x CYCLE_LIMIT ≤ runBlocks sub sk x t := by
        by_cases before : CYCLE_LIMIT ≤ t
        · exact runBlocks_mono sub sk x before
        · exact (runBlocks_eq_at_reject sk x open_t reject (by omega)).le
      exact (runBlocks_mono sub sk x (endAt_le_limit exec scan_start installedAbort pass (phase + 1) g)).trans
        (to_limit.trans fee)
    · exact price_stop t (later.trans rt) (Or.inl (Or.inr (Or.inl closed))) fee

theorem installed_fresh_ht2_hard {m : Message} {g : D → BitVec 256} {i : ℕ} {j : Level} {w : Width}
    (live : liveAt sub sk tree mark i (m, g) = some j) (fresh : physKind sub sk tree mark i (m, g) = .fresh w) :
    costHT2 sub sk m (installedTimes sk tree mark m i lowerHandoffPass) g ≤ 2100739 := by
  obtain ⟨_, n, _, _, after_scan, after_pay, op, fee, _, sel, _, _, req, table⟩ :=
    paid_launch_of_fresh sk tree mark live fresh
  have scan := live_scanAt_chosen sk tree mark live
  have fits := liveScan_fits_of_terminal sk tree mark m g live (installed_run_terminal sk (m, g))
  have time : (scanTime sk tree mark m i g).val =
      cutTime sub sk (readyOf sub sk tree mark) i (m, g) + 13 := min_eq_right fits.le
  have order : (scanTime sk tree mark m i g).val ≤ n := time.symm ▸ after_scan.trans after_pay
  rw [← time] at fee
  exact lower_hard_of_request sk tree mark scan sel req table op order fee

#print axioms lower_hard_of_request
#print axioms installed_fresh_ht2_hard
end
end Alias29.U2752.LogCap.Price.FreshStageStops
