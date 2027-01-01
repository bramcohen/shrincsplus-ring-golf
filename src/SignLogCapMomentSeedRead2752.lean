import SignLogCapMomentSeedPrefix2752
import SignLogCapMomentFreshClass2752
import SignLogIndexedBoot2752

/-! Seed visibility at live cuts on the installed signer. See FreshSeedSeen2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open Alias29.Images.FieldTree (Node)
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (startup)
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls calls_bind calls_pure eval_on_calls)
open KeygenPath (selfRunUntil)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem seed_mem_boot_or_top (sk : SecretKey) (m : Message)
    (paths : LogCap.BootPaths sk m) (h : Hash) (p : Node × Node)
    (picked : evalWithAnswerFn h (Top.root Top.scanFull sk) = some p) :
    let seed := SaltWire.seed (LogCap.tailEntry sk m)
    seed ∈ calls h (LogCap.bothRun sk m) ∨ seed ∈ calls h (Top.root Top.scanFull sk) := by
  let seed := SaltWire.seed (LogCap.tailEntry sk m)
  let top := Top.root Top.scanFull sk
  let boot := LogCap.bothRun sk m
  change seed ∈ calls h boot ∨ seed ∈ calls h top
  by_cases keySeen : seed ∈ calls h top
  · exact Or.inr keySeen
  by_cases bootSeen : seed ∈ calls h boot
  · exact Or.inl bootSeen
  let answer : BitVec 256 := if (h seed).extractLsb' 0 64 = 0#64 then 1#256 else 0#256
  let altered : Hash := fun q => if q = seed then answer else h q
  have agree (q : Query) (off : q ≠ seed) : altered q = h q := if_neg off
  have keyEq := eval_on_calls h altered top fun q hq =>
    agree q fun e => keySeen (e ▸ hq)
  have bootEq := eval_on_calls h altered boot fun q hq =>
    agree q fun e => bootSeen (e ▸ hq)
  have picked' : evalWithAnswerFn altered top = some p := keyEq.trans picked
  obtain ⟨_, original, _, _, _, _⟩ := paths h p picked
  obtain ⟨_, changed, _, _, _, _⟩ := paths altered p picked'
  have wordEq := congrArg (fun x : MachineState × ExecCost => x.1.getMem 0x18e0) bootEq
  have lowEq : (altered seed).extractLsb' 0 64 = (h seed).extractLsb' 0 64 :=
    changed.saved.lo.symm.trans (wordEq.trans original.saved.lo)
  have different : (altered seed).extractLsb' 0 64 ≠ (h seed).extractLsb' 0 64 := by
    change (if seed = seed then answer else h seed).extractLsb' 0 64 ≠
      (h seed).extractLsb' 0 64
    rw [if_pos rfl]
    by_cases low : (h seed).extractLsb' 0 64 = 0#64
    · rw [show answer = 1#256 from if_pos low, low]
      decide
    · rw [show answer = 0#256 from if_neg low]
      exact Ne.symm low
  exact (different lowEq).elim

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

theorem seedSeen_of_bootPaths {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (paths : LogCap.BootPaths sk m) (i : ℕ) (j : Level) (g : D → BitVec 256)
    (picked : ∃ p, evalWithAnswerFn (hashOf ((m, g) : Sample D))
      (Top.root Top.scanFull sk) = some p)
    (live : liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
      (keyedView mark0 (Top.root Top.scanFull sk)) i (m, g) = some j) :
    FreshCut.SeedSeen sk (Top.root Top.scanFull sk) m tree0 mark0 i g := by
  let top := Top.root Top.scanFull sk
  let tree := keyedView tree0 top
  let mark := keyedView mark0 top
  let x : Sample D := (m, g)
  let h := hashOf x
  let seed := SaltWire.seed (LogCap.tailEntry sk m)
  obtain ⟨p, pair⟩ := picked
  rcases seed_mem_boot_or_top sk m paths h p pair with bootSeen | keySeen
  · obtain ⟨tree', frame, room, _, _, _⟩ := paths h p pair
    have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
    obtain ⟨bootState, _⟩ := LogCap.boot_before_scan frame.pc (by omega)
    have bootFrame : LogCap.BootFrame (LogCap.tailEntry sk m) tree' h p (LogCap.bootRun sk m h).1 := by
      rw [bootState]
      exact frame
    obtain ⟨_, _, startupCalls⟩ := LogCap.startup_first frame.pc limit
      bootFrame.state bootFrame.counter bootFrame.paid
    have startupSeen : seed ∈ calls h (startup sk m) := by
      rw [startupCalls]
      exact bootSeen
    have stoppedSeen : seed ∈ calls h
        (selfRunUntil image LogCap.scanStop CYCLE_LIMIT (LogCap.tailEntry sk m)) := by
      simpa only [startup, calls_bind, calls_pure, List.append_nil] using startupSeen
    let n := cutTime sub sk (readyOf sub sk tree mark) i x
    have info := live_scan sub sk tree mark i j x live
    have trace := stopped_calls_prefix h image LogCap.scanStop n CYCLE_LIMIT
      (LogCap.tailEntry sk m) info.1 info.2.1 info.2.2
    exact Or.inr (Or.inl (trace.2.subset stoppedSeen))
  · exact Or.inr (Or.inr keySeen)

#print axioms seed_mem_boot_or_top
#print axioms live_scan
#print axioms seedSeen_of_bootPaths
end
end Alias29.U2752.LogCap.Price
