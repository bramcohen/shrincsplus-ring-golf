import SignLogCapMomentFreshPaidLaunch2752
import SignLogCapMomentFreshRetryReport2752
import SignLogCapLowerSupply2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report Following)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {D : Finset Query} (sk : SecretKey)
variable (tree : Sample D → MachineState) (mark : Sample D → Mark)

theorem evaluated_lower_report {x : Sample D} {i n : ℕ} {j : Level} {l : Layer}
    {fs : History Place} {p : Place} {old decoded : MachineState}
    (scan : LogCap.ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x) fs i j.val old)
    (selected : Uniform2752.GiveUp.Phys.selectPhys (mark x) fs
      (hashOf x (SaltWire.index (entryOf sub sk x) (hashOf x) i)) = some p)
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j.val+1)) l (runState sub sk x n))
    (table : LogCap.Tables (runState sub sk x n)) (op : runOpen sub sk x n) :
    ∃ r, n ≤ r ∧ runBlocks sub sk x r ≤ runBlocks sub sk x n + (LogCap.rowCost l).1 ∧
      (¬ runOpen sub sk x r ∨ runOpen sub sk x r ∧
        Report LogCap.extra p l (runState sub sk x n) (runState sub sk x r) ∧
        LogCap.Tables (runState sub sk x r)) := by
  have supply := SignerLog.Scan.Offers.lower_supply (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j.val l
  obtain ⟨u, report, _, retained, run⟩ := supply _ fs old decoded p scan selected req table
  obtain ⟨steps, fee, returned | closed⟩ := FixedSegment.reach_after (image := SignerLog.image)
    (h := hashOf x) (z := entryOf sub sk x) (n := n) op run
  · obtain ⟨open_, state⟩ := returned
    change u = runState sub sk x (n + steps) at state
    exact ⟨n + steps, Nat.le_add_right _ _, fee, .inr ⟨open_, state ▸ report, state ▸ retained⟩⟩
  · exact ⟨n + steps, Nat.le_add_right _ _, fee, .inl closed⟩

theorem evaluated_lower_handoff {x : Sample D} {i n r : ℕ} {j : Level} {l : Layer}
    {p : Place} {old decoded : MachineState}
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j.val+1)) l (runState sub sk x n))
    (report : Report LogCap.extra p l (runState sub sk x n) (runState sub sk x r))
    (table : LogCap.Tables (runState sub sk x r)) (op : runOpen sub sk x r)
    (hit : (runState sub sk x r).getReg .x10 = 1) :
    ∃ t, r ≤ t ∧ runOpen sub sk x t ∧ runBlocks sub sk x t = runBlocks sub sk x r ∧
      Following LogCap.extra old decoded p (2^25-(i+1)) (26-(j.val+1)) l (runState sub sk x t) ∧
      LogCap.Tables (runState sub sk x t) := by
  obtain ⟨_, k, _, _, run, _, _, handoff, following, _⟩ := SignerLog.Scan.PathWindow.report req report hit
  obtain ⟨open_, state, fee⟩ := ordinary_after sk op run
  refine ⟨r + k, Nat.le_add_right _ _, open_, fee, ?_⟩
  rw [state]
  exact ⟨following, LogCap.handoff_tables handoff table⟩

theorem ready_at_first_stop_of_lower_miss (m : Message) (i : ℕ) (lower : ℕ → Test)
    {j : Level} {g : D → BitVec 256} {fs : History Place} {p : Place} {l : Layer}
    {k n r : ℕ} {old decoded : MachineState}
    (scan : LogCap.ScanAt (entryOf sub sk ((m, g) : Sample D)) (tree (m, g)) (hashOf (m, g))
      (mark (m, g)) fs i j.val old)
    (req : Request LogCap.extra old decoded p (2^25-(i+1)) (26-(j.val+1)) l (runState sub sk (m, g) n))
    (report : Report LogCap.extra p l (runState sub sk (m, g) n) (runState sub sk (m, g) r))
    (table : LogCap.Tables (runState sub sk (m, g) r))
    (phase_start : endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) k g ≤ r)
    (report_before : r ≤ endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) (k + 1) g)
    (report_open : runOpen sub sk (m, g) r) (miss : (runState sub sk (m, g) r).getReg .x10 ≠ 1) :
    let t := endAt (fun h a => runAt sub sk (m, h) a) (scanTime sk tree mark m i)
      installedAbort (installedPass lower) (k + 1) g
    runOpen sub sk (m, g) t → (runState sub sk (m, g) t).pc = 0x1238 →
      readyOf sub sk tree mark (m, g) (i + 1) (j.val + 1) (runState sub sk (m, g) t) :=
  ready_at_first_stop_of_back sk tree mark m i lower phase_start report_before report_open
    (LogCap.lower_back scan req report table) (report.tag.resolve_left miss)

#print axioms evaluated_lower_report
#print axioms evaluated_lower_handoff
#print axioms ready_at_first_stop_of_lower_miss
end
end Alias29.U2752.LogCap.Price.FreshStageStops
