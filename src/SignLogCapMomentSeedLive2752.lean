import SignLogCapMomentSeedPrefix2752
import SignLogCapMomentFreshClass2752
import SignLogCapMomentTopTrace2752
import SignLogPhysicalBoot2752
import SignLogSelectedTrace2752
import SignLogCapMomentCylinder2752

/-! Seed visibility in the installed live prefix. See FreshSeedPrefixPath2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open SignerLog (image sub)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls)
open KeygenPath (selfRunUntil)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem live_scan {D : Finset Query} (s : Submission) (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)
    (i : ℕ) (j : Level) (x : Sample D) (live : liveAt s sk tree mark i x = some j) :
    let n := cutTime s sk (readyOf s sk tree mark) i x
    n ≤ CYCLE_LIMIT ∧ runOpen s sk x n ∧ LogCap.scanStop (runState s sk x n) := by
  let ready := readyOf s sk tree mark
  have status := Cuts.segment_status (L := CYCLE_LIMIT) ready
    (runOpen s sk) (runState s sk) x i j live
  obtain ⟨n, cut, time, _⟩ := Cuts.status_some status
  have htime : cutTime s sk ready i x = n := time
  have spec := Cuts.cutAt_spec cut
  change cutTime s sk ready i x ≤ CYCLE_LIMIT ∧ runOpen s sk x (cutTime s sk ready i x) ∧
    LogCap.scanStop (runState s sk x (cutTime s sk ready i x))
  rw [htime]
  obtain ⟨_, scan⟩ := spec.2.2
  exact ⟨spec.1.le, spec.2.1, scan.pc⟩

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
    obtain ⟨t, n, pc, _, _, path, miss, _, _⟩ := top_call_trace_with_boot sk m h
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

theorem seedSeen_on_live {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (live : liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g := by
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := LogCap.tailEntry sk m
  let seed := SaltWire.seed z
  obtain ⟨p, picked⟩ := live_root_selected sk m tree mark i j g live
  obtain ⟨_, n, pc, _, _, topPath, _, boot, _⟩ := top_call_trace_with_boot sk m h
  obtain ⟨hit, u, k, bootTrace⟩ := boot p picked
  have enterTrace := ((LogCap.BootProof.enter_quiet sk m).sound h).2
  have leaveTrace := ((LogCap.BootProof.leave_quiet pc hit).sound h).2
  let total := 4 + n + 1 + k
  have traced : TracePrefix h either z u total
      ((([] ++ calls h (topTree sk)) ++ []) ++ [seed]) :=
    ((enterTrace.trans topPath.trace).trans leaveTrace).trans bootTrace
  let fuel := max CYCLE_LIMIT total
  have listed : seed ∈ ((([] ++ calls h (topTree sk)) ++ []) ++ [seed]) := by simp
  have seen : seed ∈ calls h (selfRunUntil image either fuel z) :=
    traced.contains (Nat.le_max_right CYCLE_LIMIT total) seed listed
  let T := cutTime sub sk (readyOf sub sk tree mark) i x
  have info := live_scan sub sk tree mark i j x live
  have room : T ≤ fuel := info.1.trans (Nat.le_max_left CYCLE_LIMIT total)
  have trace := stopped_calls_prefix h image either T fuel z room info.2.1 (Or.inr info.2.2)
  exact Or.inr (Or.inl (trace.2.subset seen))

/-- The installed top computation supplies seed visibility for the concrete stage trace. -/
theorem installed_top_stage_trace_cyl {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → Tr D → MachineState) (mark0 : Message → Tr D → Mark)
    (i : ℕ) (j : Level) (reference : D → BitVec 256)
    (ownerAfter : Fin (CYCLE_LIMIT + 1) → (D → BitVec 256) → Fin (CYCLE_LIMIT + 1))
    (ownerMono : ∀ (start : Fin (CYCLE_LIMIT + 1)) (g : D → BitVec 256),
      start.val ≤ (ownerAfter start g).val)
    (covered : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore sub sk m n g, q ∈ D)
    (terminal : ∀ g : D → BitVec 256, ¬ runOpen sub sk (m, g) CYCLE_LIMIT) :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let sites := domTr (keyView top (m, reference))
    let st := installedStageTimes sk tree mark m i j.val ownerAfter ownerMono
    StageTraceCyl sub sk tree mark top m i j sites (fun q => reference q.val)
      (tree (m, reference)) (mark (m, reference)) st
      (fun g => lowerStageSuccess sub sk tree mark m i j.val 2 (st.tHT2 g) g)
      (fun g => lowerStageSuccess sub sk tree mark m i j.val 1 (st.tHT1 g) g)
      (fun g => lowerStageSuccess sub sk tree mark m i j.val 0 (st.tHT0 g) g) := by
  intro top tree mark sites st
  exact installed_stage_trace_cyl sk top tree0 mark0 m i j reference ownerAfter ownerMono
    covered terminal (fun g live => seedSeen_on_live sk m tree0 mark0 i j g live)

#print axioms installed_top_stage_trace_cyl
#print axioms live_scan
#print axioms live_root_selected
#print axioms seedSeen_on_live

end
end Alias29.U2752.LogCap.Price
