import SignLogCapMomentSeedRead2752
import SignLogCapMomentTopTrace2752
import SignLogPhysicalBoot2752

/-! Exclude the installed root-miss path at a live cut. See FreshSeedSeen2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Mark)
open KeygenPath (selfRunUntil)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem live_root_selected {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk tree mark i (m, g) = some j) :
    ∃ p, evalWithAnswerFn (hashOf ((m, g) : Sample D)) (Top.root Top.scanFull sk) = some p := by
  let x : Sample D := (m, g)
  let h := hashOf x
  change ∃ p, evalWithAnswerFn h (topTree sk) = some p
  cases selected : evalWithAnswerFn h (topTree sk) with
  | some p => exact ⟨p, by first | rfl | exact selected⟩
  | none =>
    exfalso
    obtain ⟨t, n, pc, _, _, path, miss, _⟩ := top_call_trace_with_miss sk m h
    obtain ⟨u, haltPC, tail, endpoint⟩ := LogCap.BootProof.miss_halt (h := h) pc (miss selected)
    have pre : Prefix image h either (LogCap.tailEntry sk m) t (4 + n) :=
      ((LogCap.BootProof.enter_quiet sk m).sound h).1.trans path.observed
    let fuel := max CYCLE_LIMIT (4 + n + 4)
    have finalState : (evalWithAnswerFn h
        (selfRunUntil image either fuel (LogCap.tailEntry sk m))).1 = u :=
      congrArg Prod.fst ((pre.trans tail).finish endpoint (Nat.le_max_right _ _))
    let T := cutTime sub sk (readyOf sub sk tree mark) i x
    have info := live_scan sub sk tree mark i j x live
    have room : T ≤ fuel := info.1.trans (Nat.le_max_left _ _)
    have reaches := (stopped_calls_prefix h image either T fuel (LogCap.tailEntry sk m)
      room info.2.1 (Or.inr info.2.2)).1
    rw [finalState] at reaches
    have away : ¬ either u := by
      unfold either
      rw [haltPC]
      decide
    exact away reaches

theorem seedSeen_on_live_bootPaths {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (paths : LogCap.BootPaths sk m) (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g :=
  seedSeen_of_bootPaths sk m tree0 mark0 paths i j g
    (live_root_selected sk m _ _ i j g live) live

#print axioms live_root_selected
#print axioms seedSeen_on_live_bootPaths
end
end Alias29.U2752.LogCap.Price
