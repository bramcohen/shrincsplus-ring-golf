import SignLogCapMomentSetup2752
import EvaluatedSplitBudget

/-! # The concrete signing trace (CERT.3.2.T) and terminal dominance (`7.8.3.5`)

See docs/reduction/SignLogCapMomentTrace2752.md.

Cut `i` is the `i`-th visit of the physical sign run to the scan PC `0x1238`. A cut is live at
level `j` when `j` is the payment word `0x18d8` at that visit, `j < 15` and
`i + 2^21 * j < 2^25`. A live transition charges the blocks from one visit to the next. The
closing transition charges every block after the last live cut.

* §1 works over an abstract visit predicate, block count and payment count. It proves the
  partition lemma `segment_status` / `segment_fee` and `terminal_fee`.
* §2 instantiates §1 on `evalWithAnswerFn (extend D ∅ x.2) (execute (s.image .sign) n …)`:
  `fee0`, `stepFee`, `live0`, `nextLive` are the trace to feed `setupTrace_of_segments`.
  `trace_guard` is its `hguard` premise and `dominates_7_8_3_5` is its `hdom` premise, with
  equality (`trace_fee_terminal`).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
noncomputable section
set_option autoImplicit false
open Classical

namespace Cuts

/-! ## 1. Cuts over an abstract run -/

variable (visit : ℕ → Prop) (L : ℕ) (comp : ℕ → ℕ) (paid : ℕ → ℕ)

/-- Number of visits before time `L`. -/
def nv : ℕ := Nat.count visit L

/-- Time of the `i`-th visit. -/
def vt (i : ℕ) : ℕ := Nat.nth visit i

/-- Cut `i` is live at the payment count `paid i` when that visit exists and the scan guard
`paid i < 15 ∧ i + 2^21 * paid i < 2^25` holds. -/
def status (i : ℕ) : Option Level :=
  if h : i < nv visit L ∧ paid i < 15 ∧ i + 2^21 * paid i < 2^25 then some ⟨paid i, h.2.1⟩
  else none

/-- Blocks through visit `i` on a live cut, and of the whole run otherwise. -/
def cut (i : ℕ) : ℕ :=
  if status visit L paid i = none then comp L else comp (vt visit i)

variable {visit L comp paid}

theorem status_some {i : ℕ} {j : Level} (h : status visit L paid i = some j) :
    i < nv visit L ∧ j.val = paid i ∧ i + 2^21 * j.val < 2^25 := by
  unfold status at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, rfl, hc.2.2⟩
  · cases h

theorem status_terminal : status visit L paid (2^25) = none := by
  unfold status
  rw [dif_neg]
  omega

theorem vt_lt {i : ℕ} (hi : i < nv visit L) : vt visit i < L :=
  Nat.nth_lt_of_lt_count hi

theorem vt_lt_succ {i : ℕ} (hi : i + 1 < nv visit L) :
    vt visit i < vt visit (i + 1) := by
  refine Nat.nth_lt_nth' (Nat.lt_succ_self i) fun hf => lt_of_lt_of_le hi ?_
  rw [nv, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn
  exact (Set.Finite.mem_toFinset hf).mpr hn.2

theorem cut_mono (mono : Monotone comp) {i : ℕ}
    (hi : status visit L paid i ≠ none) : cut visit L comp paid i ≤ cut visit L comp paid (i + 1) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi
  have hlt := (status_some hj).1
  unfold cut
  rw [if_neg hi]
  by_cases h1 : status visit L paid (i + 1) = none
  · rw [if_pos h1]
    exact mono (vt_lt hlt).le
  · rw [if_neg h1]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h1
    exact mono (vt_lt_succ (status_some hk).1).le

variable {X : Type}

/-- Partition lemma, part 1: a live segment status is the cut status. -/
theorem segment_status (visitX : X → ℕ → Prop) (paidX : X → ℕ → ℕ) (x : X) (n : ℕ)
    (j : Level)
    (h : segmentLive (fun y => status (visitX y) L (paidX y) 0)
      (fun i y _ => status (visitX y) L (paidX y) (i + 1)) n x = some j) :
    status (visitX x) L (paidX x) n = some j := by
  cases n with
  | zero => exact h
  | succ n =>
    unfold segmentLive at h
    split at h
    · cases h
    · exact h

/-- Partition lemma, part 2: the cumulative segment fee is the cut count while live and the
whole run once stopped. -/
theorem segment_fee (visitX : X → ℕ → Prop) (compX paidX : X → ℕ → ℕ)
    (mono : ∀ x, Monotone (compX x)) (x : X) (n : ℕ) :
    segmentFee (fun y => cut (visitX y) L (compX y) (paidX y) 0)
        (fun i y => cut (visitX y) L (compX y) (paidX y) (i + 1) -
          cut (visitX y) L (compX y) (paidX y) i)
        (segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1))) n x =
      if segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1)) n x = none
      then compX x L else cut (visitX x) L (compX x) (paidX x) n := by
  induction n with
  | zero =>
    change cut (visitX x) L (compX x) (paidX x) 0 = _
    by_cases h0 : status (visitX x) L (paidX x) 0 = none
    · have hs : segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1)) 0 x = none := h0
      rw [if_pos hs, cut, if_pos h0]
    · have hs : segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1)) 0 x ≠ none := h0
      rw [if_neg hs]
  | succ n ih =>
    unfold segmentFee
    cases hl : segmentLive (fun y => status (visitX y) L (paidX y) 0)
        (fun i y _ => status (visitX y) L (paidX y) (i + 1)) n x with
    | none =>
      have hs : segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1)) (n + 1) x = none := by
        unfold segmentLive
        rw [hl]
      simp only
      rw [ih, hl, if_pos rfl, if_pos hs]
    | some j =>
      have hst := segment_status (L := L) visitX paidX x n j hl
      have hlive : status (visitX x) L (paidX x) n ≠ none := by rw [hst]; exact Option.some_ne_none _
      have hs : segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1)) (n + 1) x =
          status (visitX x) L (paidX x) (n + 1) := by
        unfold segmentLive
        rw [hl]
      simp only
      rw [ih, hl, if_neg (Option.some_ne_none _), hs]
      have hm := cut_mono (mono x) hlive
      rw [Nat.add_sub_cancel' hm]
      by_cases h1 : status (visitX x) L (paidX x) (n + 1) = none
      · rw [if_pos h1, cut, if_pos h1]
      · rw [if_neg h1]

/-- At cut `2^25` the segment trace is stopped and its fee is the whole run. -/
theorem terminal_fee (visitX : X → ℕ → Prop) (compX paidX : X → ℕ → ℕ)
    (mono : ∀ x, Monotone (compX x)) (x : X) :
    segmentFee (fun y => cut (visitX y) L (compX y) (paidX y) 0)
        (fun i y => cut (visitX y) L (compX y) (paidX y) (i + 1) -
          cut (visitX y) L (compX y) (paidX y) i)
        (segmentLive (fun y => status (visitX y) L (paidX y) 0)
          (fun i y _ => status (visitX y) L (paidX y) (i + 1))) (2^25) x = compX x L := by
  have hs : segmentLive (fun y => status (visitX y) L (paidX y) 0)
      (fun i y _ => status (visitX y) L (paidX y) (i + 1)) (2^25) x = none := by
    cases h : segmentLive (fun y => status (visitX y) L (paidX y) 0)
        (fun i y _ => status (visitX y) L (paidX y) (i + 1)) (2^25) x with
    | none => rfl
    | some j =>
      have := segment_status (L := L) visitX paidX x (2^25) j h
      rw [status_terminal] at this
      cases this
  rw [segment_fee visitX compX paidX mono x, if_pos hs]

/-- The scan guard of `setupTrace_of_segments` holds for the segment trace. -/
theorem guard (visitX : X → ℕ → Prop) (paidX : X → ℕ → ℕ) (i : ℕ) (x : X) (j : Level)
    (h : segmentLive (fun y => status (visitX y) L (paidX y) 0)
      (fun i y _ => status (visitX y) L (paidX y) (i + 1)) i x = some j) :
    i + 2^21 * j.val < 2^25 :=
  (status_some (segment_status (L := L) visitX paidX x i j h)).2.2

end Cuts

/-! ## 2. The signing run -/

variable {D : Finset Query}

/-- The evaluated sign run of `s` on sample `x` with fuel `n`. -/
def runAt (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : Riscv.Execution :=
  evalWithAnswerFn (extend D ∅ x.2) (Riscv.execute (s.image .sign) n (initialState s .sign (sk, x.1)))

/-- Time `n` is a visit to the scan PC `0x1238` of a run still going. -/
def scanVisit (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : Prop :=
  n < CYCLE_LIMIT ∧ (runAt s sk x n).exit = .unfinished ∧ (runAt s sk x n).state.pc = 0x1238

/-- Blocks of the first `n` steps. -/
def runBlocks (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : ℕ :=
  (runAt s sk x n).compressions

/-- The payment word `0x18d8` at the `i`-th visit. -/
def scanPaid (s : Submission) (sk : SecretKey) (x : Sample D) (i : ℕ) : ℕ :=
  ((runAt s sk x (Cuts.vt (scanVisit s sk x) i)).state.getMem 0x18d8).toNat

/-- Initial fee: blocks through the first ready scan, or of the whole run. -/
def fee0 (s : Submission) (sk : SecretKey) (x : Sample D) : ℕ :=
  Cuts.cut (scanVisit s sk x) CYCLE_LIMIT (runBlocks s sk x) (scanPaid s sk x) 0

/-- Fee of transition `i`: from visit `i` to visit `i+1`, or to the end of the run. -/
def stepFee (s : Submission) (sk : SecretKey) (i : ℕ) (x : Sample D) : ℕ :=
  Cuts.cut (scanVisit s sk x) CYCLE_LIMIT (runBlocks s sk x) (scanPaid s sk x) (i + 1) -
    Cuts.cut (scanVisit s sk x) CYCLE_LIMIT (runBlocks s sk x) (scanPaid s sk x) i

/-- Initial live status. -/
def live0 (s : Submission) (sk : SecretKey) (x : Sample D) : Option Level :=
  Cuts.status (scanVisit s sk x) CYCLE_LIMIT (scanPaid s sk x) 0

/-- Live status after transition `i`. -/
def nextLive (s : Submission) (sk : SecretKey) (i : ℕ) (x : Sample D) (_ : Level) :
    Option Level :=
  Cuts.status (scanVisit s sk x) CYCLE_LIMIT (scanPaid s sk x) (i + 1)

theorem runBlocks_mono (s : Submission) (sk : SecretKey) (x : Sample D) :
    Monotone (runBlocks s sk x) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  unfold runBlocks runAt
  by_cases hu : (evalWithAnswerFn (extend D ∅ x.2)
      (Riscv.execute (s.image .sign) a (initialState s .sign (sk, x.1)))).exit = .unfinished
  · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.split_compressions_unfinished _ _ a _ c hu]
    exact Nat.le_add_right _ _
  · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.split_compressions_terminal _ _ a _ c hu]

/-- The terminal fee of the concrete trace is the actual block count of the sign run. -/
theorem trace_fee_terminal (s : Submission) (sk : SecretKey) (x : Sample D) :
    segmentFee (fee0 s sk) (stepFee s sk) (segmentLive (live0 s sk) (nextLive s sk)) (2^25) x =
      actual s sk x := by
  rw [actual, Submission.run_compressions]
  exact Cuts.terminal_fee (L := CYCLE_LIMIT) (scanVisit s sk) (runBlocks s sk) (scanPaid s sk)
    (runBlocks_mono s sk) x

/-- `hdom` of `setupTrace_of_segments` (`7.8.3.5`, CERT.3.2.8) for the concrete trace. -/
theorem dominates_7_8_3_5 (s : Submission) (sk : SecretKey) (x : Sample D) :
    actual s sk x ≤
      segmentFee (fee0 s sk) (stepFee s sk) (segmentLive (live0 s sk) (nextLive s sk)) (2^25) x :=
  (trace_fee_terminal s sk x).ge

/-- `hguard` of `setupTrace_of_segments` for the concrete trace. -/
theorem trace_guard (s : Submission) (sk : SecretKey) (i : ℕ) (x : Sample D) (j : Level)
    (h : segmentLive (live0 s sk) (nextLive s sk) i x = some j) : i + 2^21 * j.val < 2^25 :=
  Cuts.guard (L := CYCLE_LIMIT) (scanVisit s sk) (scanPaid s sk) i x j h

#print axioms Cuts.status_some
#print axioms Cuts.status_terminal
#print axioms Cuts.vt_lt
#print axioms Cuts.vt_lt_succ
#print axioms Cuts.cut_mono
#print axioms Cuts.segment_status
#print axioms Cuts.segment_fee
#print axioms Cuts.terminal_fee
#print axioms Cuts.guard
#print axioms runBlocks_mono
#print axioms trace_fee_terminal
#print axioms dominates_7_8_3_5
#print axioms trace_guard

end
end Alias29.U2752.LogCap.Price
