import SignLogA5Packed2752
import SignLogCapMomentSkipClock2752
import SignLogCapMomentFresh2752

/-! No final hash charge after the typed Owner return.
See docs/reduction/SharedReplayOwnerOutput2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (issued)
open SignerLog.Scan.TargetStages.Issue (TracePrefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open SignerLog.Scan.TargetStages.Retry.A5 (packed)
open KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls calls_pure)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (blockRate_pow_le_priceQ priceQ)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private theorem empty_stopped_steps (h : Hash) (stop : MachineState → Prop) (k : ℕ)
    (s : MachineState) (empty : calls h (selfRunUntil image stop k s) = []) :
    ∃ n c, Steps image s n c (evalWithAnswerFn h (selfRunUntil image stop k s)).1 := by
  induction k generalizing s with
  | zero => exact ⟨0, 0, Steps.refl s⟩
  | succ k ih =>
    simp only [selfRunUntil]
    split
    · exact ⟨0, 0, Steps.refl s⟩
    next go =>
      split
      · exact ⟨0, 0, Steps.refl s⟩
      next op =>
        split
        next valid =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          have trace := (TracePrefix.hash (h := h) go op valid.1 valid.2) k
          rw [Nat.add_comm k 1, empty] at trace
          cases trace
        · exact ⟨0, 0, Steps.refl s⟩
      next i _ op =>
        split
        · exact ⟨0, 0, Steps.refl s⟩
        next u step =>
          have trace := (TracePrefix.ordinary (h := h) go op step) k
          rw [Nat.add_comm k 1, empty, List.nil_append] at trace
          obtain ⟨n, c, path⟩ := ih u trace.symm
          simp only [evalWithAnswerFn_map]
          exact ⟨_, _, Steps.step op step path⟩

private theorem owner_output_segment (h : Hash) {s : MachineState} (typed : Typed s) :
    ∃ o, FixedSegment image h (fun _ => False) s 0 o := by
  obtain ⟨u, k, path, trace, _, halt, _⟩ := packed h s typed
  have atEnd := congrArg Prod.fst (path 0)
  rw [Nat.zero_add] at atEnd
  change (evalWithAnswerFn h (selfRunUntil image ownerStop k s)).1 = u at atEnd
  have empty := trace 0
  rw [Nat.zero_add] at empty
  simp only [selfRunUntil, calls_pure, List.nil_append] at empty
  obtain ⟨n, c, steps⟩ := empty_stopped_steps h ownerStop k s empty
  rw [atEnd] at steps
  unfold issued at halt
  split at halt
  next op =>
    have mode : u.getReg .x5 = 1 := (of_decide_eq_true halt).1
    exact ⟨_, .steps steps (.closed (.stop op mode))⟩
  · contradiction

variable {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark)

/-- The installed pack and successful halt after a typed Owner result use zero blocks. -/
theorem runBlocks_eq_after_typed_owner {x : Sample D} {t r : ℕ}
    (op : runOpen sub sk x t) (typed : Typed (runState sub sk x t)) (later : t ≤ r) :
    runBlocks sub sk x r = runBlocks sub sk x t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le later
  obtain ⟨_, run⟩ := owner_output_segment (hashOf x) typed
  have zero := Nat.le_zero.mp (run.sound k).1
  unfold runBlocks runAt
  rw [split_compressions_unfinished _ _ t _ k op]
  change runBlocks sub sk x t +
    (evalWithAnswerFn (hashOf x) (execute image k (runState sub sk x t))).compressions =
    runBlocks sub sk x t
  rw [zero, Nat.add_zero]

/-- The terminal shared tail has unit moment at a typed Owner pass, once earlier
eligible successor cuts have been excluded. -/
theorem shared_owner_output_unit {x : Sample D} {i t : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i x = some j)
    (op : runOpen sub sk x t) (within : t ≤ CYCLE_LIMIT)
    (typed : Typed (runState sub sk x t))
    (quiet : ∀ r, cutTime sub sk (readyOf sub sk tree mark) i x < r → r < t →
      r < CYCLE_LIMIT → runOpen sub sk x r →
      ¬ (readyOf sub sk tree mark x (i + 1) j.val (runState sub sk x r) ∨
        readyOf sub sk tree mark x (i + 1) (j.val + 1) (runState sub sk x r))) :
    feeAt sub sk tree mark (i + 1) x = runBlocks sub sk x t ∧
      liveAt sub sk tree mark (i + 1) x = none := by
  let R := readyOf sub sk tree mark
  have stable {r : ℕ} (later : t ≤ r) :=
    runBlocks_eq_after_typed_owner sk op typed later
  have old := cutAt_of_live sk tree mark live
  have absent : liveAt sub sk tree mark (i + 1) x = none := by
    by_contra present
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp present
    have next := cutAt_of_live sk tree mark hl
    have before : Cuts.Quiet (R x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
        i j.val (cutTime sub sk R i x) (t - 1) := by
      intro r later small cap op'
      exact quiet r later (by omega) cap op'
    have first := Cuts.next_after old before next
    let r := cutTime sub sk R (i + 1) x
    have reached : t ≤ r := by change t - 1 < r at first; omega
    obtain ⟨_, op', rd⟩ := Cuts.cutAt_spec next
    have pay := (ready_clock sk tree mark op' rd).2
    change runBlocks sub sk x (r + 13) = runBlocks sub sk x r + 1 at pay
    rw [stable (reached.trans (Nat.le_add_right r 13)), stable reached] at pay
    omega
  have none : Cuts.status (R x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT (i + 1) = none := by
    change segmentLive (live0 sub sk R) (nextLive sub sk R) i x = some j at live
    change segmentLive (live0 sub sk R) (nextLive sub sk R) (i + 1) x = none at absent
    rw [segmentLive, live] at absent
    exact absent
  refine ⟨?_, absent⟩
  rw [feeAt_succ_cut sk tree mark live]
  unfold Cuts.cut
  rw [if_pos none]
  exact stable within

theorem shared_owner_output_price {x : Sample D} {i t : ℕ}
    (h : feeAt sub sk tree mark (i + 1) x = runBlocks sub sk x t ∧
      liveAt sub sk tree mark (i + 1) x = none) :
    blockRate BUDGET_SIGN ^ (feeAt sub sk tree mark (i + 1) x - runBlocks sub sk x t) *
      (liveAt sub sk tree mark (i + 1) x).elim 1 sheet15Flow.value ≤ (priceQ 154 : ℝ) := by
  rw [h.1, h.2, Nat.sub_self, pow_zero, one_mul]
  exact (one_le_pow₀ (blockRate_one BUDGET_SIGN)).trans (blockRate_pow_le_priceQ (n := 154) (by decide))

#print axioms runBlocks_eq_after_typed_owner
#print axioms shared_owner_output_unit
#print axioms shared_owner_output_price

end
end Alias29.U2752.LogCap.Price
