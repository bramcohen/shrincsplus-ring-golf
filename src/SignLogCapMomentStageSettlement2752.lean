import SignLogCapMomentStageFirstHit2752
import SignLogCapMomentStageBounds2752
import SignLogCapMomentTail2752

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Uniform2752.SignSheet15 (quotes15 nextValAt)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Cuts

private theorem next_count {M : Type} {ready : ℕ → ℕ → M → Prop}
    {U : ℕ → Prop} {S : ℕ → M} {L i n j t k : ℕ}
    (prev : cutAt ready U S L i = some (n, j))
    (next : cutAt ready U S L (i + 1) = some (t, k)) : k = j ∨ k = j + 1 := by
  unfold cutAt at next
  rw [prev] at next
  simp only at next
  split at next
  · cases next
    split <;> simp
  · cases next

private theorem next_none_of_quiet {M : Type} {ready : ℕ → ℕ → M → Prop}
    {U : ℕ → Prop} {S : ℕ → M} {L i n j : ℕ}
    (prev : cutAt ready U S L i = some (n, j))
    (quiet : Quiet ready U S L i j n L) : cutAt ready U S L (i + 1) = none := by
  cases next : cutAt ready U S L (i + 1) with
  | none => rfl
  | some p =>
    obtain ⟨t, k⟩ := p
    exact False.elim (Nat.not_lt_of_ge (cutAt_spec next).1.le (next_after prev quiet next))

end Cuts

namespace FreshStageStops

variable {D : Finset Query}
variable (sk : SecretKey) (tree : Sample D → MachineState) (mark : Sample D → Mark)

abbrev QuietBefore (i : ℕ) (j : Level) (x : Sample D) (t : ℕ) : Prop :=
  ∀ n, cutTime sub sk (readyOf sub sk tree mark) i x < n → n < t →
    n < CYCLE_LIMIT → runOpen sub sk x n →
    ¬ (readyOf sub sk tree mark x (i + 1) j.val (runState sub sk x n) ∨
      readyOf sub sk tree mark x (i + 1) (j.val + 1) (runState sub sk x n))

abbrev PaidQuiet (i : ℕ) (j : Level) (x : Sample D) (t : ℕ) : Prop :=
  Cuts.Quiet (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
    CYCLE_LIMIT i j.val (cutTime sub sk (readyOf sub sk tree mark) i x) t

def FailedFee (i : ℕ) (j : Level) (x : Sample D) (t : ℕ) : Prop :=
  feeAt sub sk tree mark (i + 1) x ≤ runBlocks sub sk x t ∧
    (liveAt sub sk tree mark (i + 1) x = none ∨ ∃ h : j.val + 1 < 15,
      liveAt sub sk tree mark (i + 1) x = some ⟨j.val + 1, h⟩)

def ClosingFee (i : ℕ) (x : Sample D) (t tail : ℕ) : Prop :=
  feeAt sub sk tree mark (i + 1) x ≤ runBlocks sub sk x t + tail ∧
    liveAt sub sk tree mark (i + 1) x = none

private theorem next_live_eq_status {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j) :
    liveAt sub sk tree mark (i + 1) x =
      Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
        CYCLE_LIMIT (i + 1) := by
  unfold liveAt at live ⊢
  unfold segmentLive
  rw [live] <;> rfl

theorem failedFee_of_retry {i t : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (later : cutTime sub sk (readyOf sub sk tree mark) i x < t) (inside : t < CYCLE_LIMIT)
    (op : runOpen sub sk x t) (quiet : QuietBefore sk tree mark i j x t)
    (ready : readyOf sub sk tree mark x (i + 1) (j.val + 1) (runState sub sk x t)) :
    FailedFee sk tree mark i j x t := by
  have prev := cutAt_of_live sk tree mark live
  obtain ⟨k, next⟩ := Cuts.next_at prev later inside op (Or.inr ready) quiet
  have right : k = j.val + 1 := by
    rcases Cuts.next_count prev next with same | inc
    · have wrong := (Cuts.cutAt_spec next).2.2
      rw [same] at wrong
      obtain ⟨_, left⟩ := wrong
      obtain ⟨_, right⟩ := ready
      have conflict := left.paid.symm.trans right.paid
      omega
    · exact inc
  rw [right] at next
  have active := LogCap.Ready.active ready
  have status : Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
      CYCLE_LIMIT (i + 1) = some ⟨j.val + 1, active.1⟩ := by
    unfold Cuts.status
    rw [next]
    simp only [dif_pos active]
  refine ⟨?_, Or.inr ⟨active.1, (next_live_eq_status sk tree mark live).trans status⟩⟩
  rw [feeAt_succ_cut sk tree mark live, Cuts.cut, status, if_neg (by simp), Cuts.time, next] <;>
    exact le_rfl

theorem closingFee_of_quiet {i t tail : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (quiet : PaidQuiet sk tree mark i j x CYCLE_LIMIT)
    (charge : runBlocks sub sk x CYCLE_LIMIT ≤ runBlocks sub sk x t + tail) :
    ClosingFee sk tree mark i x t tail := by
  have next := Cuts.next_none_of_quiet (cutAt_of_live sk tree mark live) quiet
  have status : Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
      CYCLE_LIMIT (i + 1) = none := by unfold Cuts.status; rw [next]
  refine ⟨?_, (next_live_eq_status sk tree mark live).trans status⟩
  rw [feeAt_succ_cut sk tree mark live, Cuts.cut, if_pos status]
  exact charge

theorem failedFee_of_exit {i t : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j) (fit : t ≤ CYCLE_LIMIT)
    (quiet : QuietBefore sk tree mark i j x t) (closed : ¬ runOpen sub sk x t) :
    FailedFee sk tree mark i j x t := by
  have all : PaidQuiet sk tree mark i j x CYCLE_LIMIT := by
    intro n after _ before op
    have early : n < t := by
      by_contra! late
      exact closed (runOpen_down sk late op)
    exact quiet n after early before op
  have charge : runBlocks sub sk x CYCLE_LIMIT ≤ runBlocks sub sk x t + 0 := by
    rw [runBlocks_stable sk closed fit, Nat.add_zero]
  obtain ⟨fee, stopped⟩ := closingFee_of_quiet sk tree mark live all charge
  exact ⟨by simpa only [Nat.add_zero] using fee, Or.inl stopped⟩

theorem failedFee_of_limit {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j)
    (quiet : QuietBefore sk tree mark i j x CYCLE_LIMIT) :
    FailedFee sk tree mark i j x CYCLE_LIMIT := by
  have all : PaidQuiet sk tree mark i j x CYCLE_LIMIT :=
    fun n after _ before op => quiet n after before before op
  have charge : runBlocks sub sk x CYCLE_LIMIT ≤ runBlocks sub sk x CYCLE_LIMIT + 0 := by simp
  obtain ⟨fee, stopped⟩ := closingFee_of_quiet sk tree mark live all charge
  exact ⟨by simpa only [Nat.add_zero] using fee, Or.inl stopped⟩

theorem no_abort_before_stop (run : (D → BitVec 256) → ℕ → Riscv.Execution)
    (scan : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)) (abort : Test) (pass : ℕ → Test)
    (g : D → BitVec 256) (k : ℕ) (past : ∀ p < k, succeeds run scan abort pass p g)
    {n : ℕ} (start : (scan g).val ≤ n) (before : n < endAt run scan abort pass (k + 1) g) :
    ¬ abortAt abort n (run g n) :=
  Chain.stage_quiet (run := run) (fun h => (scan h).val) (stopAt abort pass)
    (fun p t e => pass p t e ∧ ¬ abortAt abort t e) (abortAt abort)
    (fun _ _ _ bad => Or.inl bad) (fun _ _ _ ok => ok.2) g k past n start before

theorem stageTime_eq_after_failure (run : (D → BitVec 256) → ℕ → Riscv.Execution)
    (scan : (D → BitVec 256) → Fin (CYCLE_LIMIT + 1)) (abort : Test) (pass : ℕ → Test)
    (g : D → BitVec 256) {k r : ℕ} (later : k + 1 ≤ r) (fail : ¬ succeeds run scan abort pass k g) :
    stageTime run scan abort pass r g = stageTime run scan abort pass (k + 1) g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le later
  exact Fin.ext (endAt_eq_after_failure run scan abort pass k d g fail)

theorem hstop_of_settlement (abort : Test) (pass : ℕ → Test) (m : Message)
    (i : ℕ) (j : Level) (g : D → BitVec 256)
    (failed : ∀ k < 4,
      (∀ p < k, succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass p g) →
      ¬ succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass k g →
      FailedFee sk tree mark i j (m, g)
        (endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass (k + 1) g))
    (owner :
      (∀ k < 4, succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass k g) →
      ClosingFee sk tree mark i (m, g)
        (endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass 4 g) 154) :
    let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
    let scan := scanTime sk tree mark m i
    let st := times exec scan abort pass
    let ok := fun k => succeeds exec scan abort pass k g
    (¬ ok 0 → costHT1 sub sk m st g = 0 ∧ costHT0 sub sk m st g = 0 ∧
      costOwn sub sk m st g = 0 ∧ costTerm sub sk tree mark m i st g = 0 ∧
      (liveAt sub sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
    (ok 0 → ¬ ok 1 → costHT0 sub sk m st g = 0 ∧ costOwn sub sk m st g = 0 ∧
      costTerm sub sk tree mark m i st g = 0 ∧
      (liveAt sub sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
    (ok 0 → ok 1 → ¬ ok 2 → costOwn sub sk m st g = 0 ∧ costTerm sub sk tree mark m i st g = 0 ∧
      (liveAt sub sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
    (ok 0 → ok 1 → ok 2 → ¬ ok 3 → costTerm sub sk tree mark m i st g = 0 ∧
      (liveAt sub sk tree mark (i + 1) (m, g)).elim 1 sheet15Flow.value ≤ (nextValAt quotes15 j : ℝ)) ∧
    (ok 0 → ok 1 → ok 2 → ok 3 → costTerm sub sk tree mark m i st g ≤ 154 ∧
      liveAt sub sk tree mark (i + 1) (m, g) = none) := by
  let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
  let scan := scanTime sk tree mark m i
  let st := times exec scan abort pass
  let ok := succeeds exec scan abort pass
  apply hstop_of_collapsed_times sub sk tree mark m st (ok 0) (ok 1) (ok 2) (ok 3) g
  · intro fail
    have h1 := stageTime_eq_after_failure exec scan abort pass g (k := 0) (r := 2) (by decide) fail
    have h0 := stageTime_eq_after_failure exec scan abort pass g (k := 0) (r := 3) (by decide) fail
    have own : st.tOwn g = st.tHT2 g :=
      stageTime_eq_after_failure exec scan abort pass g (k := 0) (r := 4) (by decide) fail
    refine ⟨h1, h0, own, ?_⟩
    change FailedFee sk tree mark i j (m, g) (st.tOwn g).val
    rw [own]
    exact failed 0 (by decide) (fun p early => (Nat.not_lt_zero p early).elim) fail
  · intro passed0 fail
    have h0 := stageTime_eq_after_failure exec scan abort pass g (k := 1) (r := 3) (by decide) fail
    have own : st.tOwn g = st.tHT1 g :=
      stageTime_eq_after_failure exec scan abort pass g (k := 1) (r := 4) (by decide) fail
    refine ⟨h0, own, ?_⟩
    change FailedFee sk tree mark i j (m, g) (st.tOwn g).val
    rw [own]
    refine failed 1 (by decide) ?_ fail
    intro p early
    interval_cases p
    exact passed0
  · intro passed0 passed1 fail
    have own : st.tOwn g = st.tHT0 g :=
      stageTime_eq_after_failure exec scan abort pass g (k := 2) (r := 4) (by decide) fail
    refine ⟨own, ?_⟩
    change FailedFee sk tree mark i j (m, g) (st.tOwn g).val
    rw [own]
    refine failed 2 (by decide) ?_ fail
    intro p early
    interval_cases p
    · exact passed0
    · exact passed1
  · intro passed0 passed1 passed2 fail
    refine failed 3 (by decide) ?_ fail
    intro p early
    interval_cases p
    · exact passed0
    · exact passed1
    · exact passed2
  · intro h0 h1 h2 h3
    apply owner
    intro k hk
    interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3

#print axioms failedFee_of_retry
#print axioms closingFee_of_quiet
#print axioms failedFee_of_exit
#print axioms failedFee_of_limit
#print axioms no_abort_before_stop
#print axioms stageTime_eq_after_failure
#print axioms hstop_of_settlement
end FreshStageStops
end
end Alias29.U2752.LogCap.Price
