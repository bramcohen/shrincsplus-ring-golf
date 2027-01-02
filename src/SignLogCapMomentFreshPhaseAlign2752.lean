import SignLogCapMomentStoppedPrefix2752
import SignLogCapMomentFreshLaunchQuiet2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Finset Classical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {D : Finset Query} (sk : SecretKey) (m : Message) (g : D → BitVec 256)
variable (scan : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)) (lower : ℕ → Test)

theorem endAt_eq_of_stopped_prefix {p a k : ℕ} {t : MachineState} {guard : MachineState → Prop}
    (start : endAt (fun h n => runAt sub sk (m, h) n) scan installedAbort (installedPass lower) p g = a)
    (op : runOpen sub sk (m, g) a)
    (path : Prefix SignerLog.image (hashOf ((m, g) : Sample D)) guard (runState sub sk (m, g) a) t k)
    (fit : a + k ≤ CYCLE_LIMIT)
    (detect : ∀ n, a ≤ n → n < a + k → installedPass lower p n (runAt sub sk (m, g) n) →
      guard (runState sub sk (m, g) n))
    (scan_entry : ∀ s : MachineState, s.pc = 0x1238 → guard s)
    (endpoint : stopAt installedAbort (installedPass lower) p (a + k) (runAt sub sk (m, g) (a + k))) :
    endAt (fun h n => runAt sub sk (m, h) n) scan installedAbort (installedPass lower) (p + 1) g = a + k := by
  let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
  let x : Sample D := (m, g)
  let finish := endAt exec scan installedAbort (installedPass lower) (p + 1) g
  obtain ⟨still_open, _, early⟩ := evaluated_stopped_prefix sk x op path
  have start_le : a ≤ finish := by
    change endAt exec scan installedAbort (installedPass lower) p g = a at start
    rw [← start]
    exact Chain.le_firstAfter exec (stopAt installedAbort (installedPass lower) p) _ g
  apply le_antisymm
  · by_contra! late
    have start_before : endAt exec scan installedAbort (installedPass lower) p g ≤ a + k :=
      start.trans_le (Nat.le_add_right _ _)
    exact Chain.firstAfter_min exec start_before late endpoint
  · by_contra! premature
    have opened := runOpen_down sk premature.le still_open
    have quiet := early finish start_le premature
    rcases endAt_next_hits exec scan installedAbort (installedPass lower) p g with fault | passed
    · rcases fault with limit | closed | scan_pc
      · change finish = CYCLE_LIMIT at limit
        omega
      · exact closed opened
      · exact quiet (scan_entry _ scan_pc)
    · exact quiet (detect finish start_le premature passed)

#print axioms endAt_eq_of_stopped_prefix
end Alias29.U2752.LogCap.Price.FreshStageStops
