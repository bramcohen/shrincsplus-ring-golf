import SignLogCapMomentSetup2752
import EvaluatedSplitBudget

/-! # The concrete signing trace (CERT.3.2.T) and terminal dominance (`7.8.3.5`)

See docs/reduction/SignLogCapMomentTrace2752.md.

The trace is read off the physical sign run along a ready predicate `ready i j` (in use,
`LogCap.Ready z tree h mark` of the 7.7 witness). Cut `0` is the first time the run is
unfinished and `ready 0 0` holds. After a cut at time `n` and payment count `j`, cut `i+1` is the
first later time at which `ready (i+1) j` or `ready (i+1) (j+1)` holds. A cut is live when
`j < 15` and `i + 2^21 * j < 2^25`. A live transition charges the blocks from one cut to the
next. The closing transition charges every block after the last live cut.

* §1 works over an abstract run: states `S n`, an unfinished flag `U n`, a block count `comp n`
  monotone in `n`, and a fuel `L`. It defines the cuts and proves the partition lemma
  (`segment_status`, `segment_fee`), `terminal_fee`, `guard` and `cut_ready`.
* §2 instantiates §1 on `evalWithAnswerFn (extend D ∅ x.2) (execute (s.image .sign) n …)`:
  `fee0`, `stepFee`, `live0` and `nextLive` are the trace to feed `setupTrace_of_segments`.
  `trace_guard` is its `hguard` premise and `dominates_7_8_3_5` its `hdom` premise, with
  equality (`trace_fee_terminal`), for every ready predicate.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest RiscvZkvm.Rv64
noncomputable section
set_option autoImplicit false
open Classical

namespace Cuts

/-! ## 1. Cuts over an abstract run -/

variable {M : Type} (ready : ℕ → ℕ → M → Prop) (U : ℕ → Prop) (S : ℕ → M) (L : ℕ)

/-- Time and payment count of cut `i`, if the run reaches it. -/
def cutAt : ℕ → Option (ℕ × ℕ)
  | 0 => if h : ∃ n, n < L ∧ U n ∧ ready 0 0 (S n) then some (Nat.find h, 0) else none
  | i + 1 =>
    match cutAt i with
    | none => none
    | some (n, j) =>
      if h : ∃ m, n < m ∧ m < L ∧ U m ∧ (ready (i + 1) j (S m) ∨ ready (i + 1) (j + 1) (S m))
      then some (Nat.find h, if ready (i + 1) j (S (Nat.find h)) then j else j + 1)
      else none

/-- Time of cut `i` (`0` when the run does not reach it). -/
def time (i : ℕ) : ℕ := ((cutAt ready U S L i).map Prod.fst).getD 0

/-- Cut `i` is live at its payment count `j` when `j < 15` and `i + 2^21 * j < 2^25`. -/
def status (i : ℕ) : Option Level :=
  match cutAt ready U S L i with
  | none => none
  | some (_, j) => if h : j < 15 ∧ i + 2^21 * j < 2^25 then some ⟨j, h.1⟩ else none

/-- Blocks through cut `i` when it is live, and of the whole run otherwise. -/
def cut (comp : ℕ → ℕ) (i : ℕ) : ℕ :=
  if status ready U S L i = none then comp L else comp (time ready U S L i)

variable {ready U S L}

theorem cutAt_spec {i n j : ℕ} (h : cutAt ready U S L i = some (n, j)) :
    n < L ∧ U n ∧ ready i j (S n) := by
  cases i with
  | zero =>
    unfold cutAt at h
    split at h
    · rename_i e
      cases h
      exact (Nat.find_spec e)
    · cases h
  | succ i =>
    unfold cutAt at h
    split at h
    · cases h
    · rename_i n0 j0 _
      split at h
      · rename_i e
        cases h
        obtain ⟨_, hm, hu, hr⟩ := Nat.find_spec e
        refine ⟨hm, hu, ?_⟩
        by_cases hj : ready (i + 1) j0 (S (Nat.find e))
        · rw [if_pos hj]; exact hj
        · rw [if_neg hj]; exact hr.resolve_left hj
      · cases h

theorem cutAt_succ {i n j m k : ℕ} (h : cutAt ready U S L i = some (n, j))
    (h' : cutAt ready U S L (i + 1) = some (m, k)) : n < m := by
  unfold cutAt at h'
  rw [h] at h'
  simp only at h'
  split at h'
  · rename_i e
    cases h'
    exact (Nat.find_spec e).1
  · cases h'

theorem status_some {i : ℕ} {j : Level} (h : status ready U S L i = some j) :
    ∃ n, cutAt ready U S L i = some (n, j.val) ∧ time ready U S L i = n ∧
      i + 2^21 * j.val < 2^25 := by
  unfold status at h
  split at h
  · cases h
  · rename_i n j0 e
    split at h
    · rename_i hc
      cases h
      refine ⟨n, e, ?_, hc.2⟩
      unfold time
      rw [e]
      rfl
    · cases h

theorem status_of_le {i : ℕ} (hi : 2^25 ≤ i) : status ready U S L i = none := by
  unfold status
  split
  · rfl
  · rw [dif_neg]
    omega

theorem status_terminal : status ready U S L (2^25) = none := status_of_le le_rfl

/-- A live cut is a ready state of the unfinished run, before fuel `L`. -/
theorem cut_ready {i : ℕ} {j : Level} (h : status ready U S L i = some j) :
    time ready U S L i < L ∧ U (time ready U S L i) ∧ ready i j.val (S (time ready U S L i)) := by
  obtain ⟨n, e, ht, _⟩ := status_some h
  rw [ht]
  exact cutAt_spec e

theorem cut_mono {comp : ℕ → ℕ} (mono : Monotone comp) {i : ℕ}
    (hi : status ready U S L i ≠ none) :
    cut ready U S L comp i ≤ cut ready U S L comp (i + 1) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨n, e, ht, _⟩ := status_some hj
  have hn := (cutAt_spec e).1
  unfold cut
  rw [if_neg hi, ht]
  by_cases h1 : status ready U S L (i + 1) = none
  · rw [if_pos h1]
    exact mono hn.le
  · rw [if_neg h1]
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨m, e', ht', _⟩ := status_some hk
    rw [ht']
    exact mono (cutAt_succ e e').le

variable {X : Type}

/-- Partition lemma, part 1: a live segment status is the cut status. -/
theorem segment_status (readyX : X → ℕ → ℕ → M → Prop) (UX : X → ℕ → Prop)
    (SX : X → ℕ → M) (x : X) (n : ℕ) (j : Level)
    (h : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
      (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) n x = some j) :
    status (readyX x) (UX x) (SX x) L n = some j := by
  cases n with
  | zero => exact h
  | succ n =>
    unfold segmentLive at h
    split at h
    · cases h
    · exact h

/-- Partition lemma, part 2: the cumulative segment fee is the cut count while live and the
whole run once stopped. -/
theorem segment_fee (readyX : X → ℕ → ℕ → M → Prop) (UX : X → ℕ → Prop) (SX : X → ℕ → M)
    (compX : X → ℕ → ℕ) (mono : ∀ x, Monotone (compX x)) (x : X) (n : ℕ) :
    segmentFee (fun y => cut (readyX y) (UX y) (SX y) L (compX y) 0)
        (fun i y => cut (readyX y) (UX y) (SX y) L (compX y) (i + 1) -
          cut (readyX y) (UX y) (SX y) L (compX y) i)
        (segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1))) n x =
      if segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) n x = none
      then compX x L else cut (readyX x) (UX x) (SX x) L (compX x) n := by
  induction n with
  | zero =>
    change cut (readyX x) (UX x) (SX x) L (compX x) 0 = _
    by_cases h0 : status (readyX x) (UX x) (SX x) L 0 = none
    · have hs : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) 0 x = none := h0
      rw [if_pos hs, cut, if_pos h0]
    · have hs : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) 0 x ≠ none := h0
      rw [if_neg hs]
  | succ n ih =>
    unfold segmentFee
    cases hl : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
        (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) n x with
    | none =>
      have hs : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) (n + 1) x = none := by
        unfold segmentLive
        rw [hl]
      simp only
      rw [ih, hl, if_pos rfl, if_pos hs]
    | some j =>
      have hst := segment_status (L := L) readyX UX SX x n j hl
      have hlive : status (readyX x) (UX x) (SX x) L n ≠ none := by
        rw [hst]; exact Option.some_ne_none _
      have hs : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) (n + 1) x =
          status (readyX x) (UX x) (SX x) L (n + 1) := by
        unfold segmentLive
        rw [hl]
      simp only
      rw [ih, hl, if_neg (Option.some_ne_none _), hs]
      have hm := cut_mono (mono x) hlive
      rw [Nat.add_sub_cancel' hm]
      by_cases h1 : status (readyX x) (UX x) (SX x) L (n + 1) = none
      · rw [if_pos h1, cut, if_pos h1]
      · rw [if_neg h1]

/-- At cut `2^25` the segment trace is stopped and its fee is the whole run. -/
theorem terminal_fee (readyX : X → ℕ → ℕ → M → Prop) (UX : X → ℕ → Prop) (SX : X → ℕ → M)
    (compX : X → ℕ → ℕ) (mono : ∀ x, Monotone (compX x)) (x : X) :
    segmentFee (fun y => cut (readyX y) (UX y) (SX y) L (compX y) 0)
        (fun i y => cut (readyX y) (UX y) (SX y) L (compX y) (i + 1) -
          cut (readyX y) (UX y) (SX y) L (compX y) i)
        (segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
          (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1))) (2^25) x = compX x L := by
  have hs : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
      (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) (2^25) x = none := by
    cases h : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
        (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) (2^25) x with
    | none => rfl
    | some j =>
      have := segment_status (L := L) readyX UX SX x (2^25) j h
      rw [status_terminal] at this
      cases this
  rw [segment_fee readyX UX SX compX mono x, if_pos hs]

/-- The scan guard of `setupTrace_of_segments` holds for the segment trace. -/
theorem guard (readyX : X → ℕ → ℕ → M → Prop) (UX : X → ℕ → Prop) (SX : X → ℕ → M)
    (i : ℕ) (x : X) (j : Level)
    (h : segmentLive (fun y => status (readyX y) (UX y) (SX y) L 0)
      (fun i y _ => status (readyX y) (UX y) (SX y) L (i + 1)) i x = some j) :
    i + 2^21 * j.val < 2^25 := by
  obtain ⟨_, _, _, hg⟩ := status_some (segment_status (L := L) readyX UX SX x i j h)
  exact hg

end Cuts

/-! ## 2. The signing run -/

variable {D : Finset Query}

/-- The evaluated sign run of `s` on sample `x` with fuel `n`. -/
def runAt (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : Riscv.Execution :=
  evalWithAnswerFn (extend D ∅ x.2) (Riscv.execute (s.image .sign) n (initialState s .sign (sk, x.1)))

/-- The run has not stopped within `n` steps, so its state is the state after `n` steps. -/
def runOpen (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : Prop :=
  (runAt s sk x n).exit = .unfinished

/-- The machine state after `n` steps. -/
def runState (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : MachineState :=
  (runAt s sk x n).state

/-- Blocks of the first `n` steps. -/
def runBlocks (s : Submission) (sk : SecretKey) (x : Sample D) (n : ℕ) : ℕ :=
  (runAt s sk x n).compressions

variable (s : Submission) (sk : SecretKey) (ready : Sample D → ℕ → ℕ → MachineState → Prop)

/-- Initial fee: blocks through the first ready scan, or of the whole run. -/
def fee0 (x : Sample D) : ℕ :=
  Cuts.cut (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT (runBlocks s sk x) 0

/-- Fee of transition `i`: from cut `i` to cut `i+1`, or to the end of the run. -/
def stepFee (i : ℕ) (x : Sample D) : ℕ :=
  Cuts.cut (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT (runBlocks s sk x) (i + 1) -
    Cuts.cut (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT (runBlocks s sk x) i

/-- Initial live status. -/
def live0 (x : Sample D) : Option Level :=
  Cuts.status (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT 0

/-- Live status after transition `i`. -/
def nextLive (i : ℕ) (x : Sample D) (_ : Level) : Option Level :=
  Cuts.status (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT (i + 1)

/-- Time of cut `i` in the run. -/
def cutTime (i : ℕ) (x : Sample D) : ℕ :=
  Cuts.time (ready x) (runOpen s sk x) (runState s sk x) CYCLE_LIMIT i

theorem runBlocks_mono (x : Sample D) : Monotone (runBlocks s sk x) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  unfold runBlocks runAt
  by_cases hu : (evalWithAnswerFn (extend D ∅ x.2)
      (Riscv.execute (s.image .sign) a (initialState s .sign (sk, x.1)))).exit = .unfinished
  · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.split_compressions_unfinished _ _ a _ c hu]
    exact Nat.le_add_right _ _
  · rw [ShrincsGolfCandidate.M167_2832.Machine.Rv.split_compressions_terminal _ _ a _ c hu]

/-- The terminal fee of the concrete trace is the actual block count of the sign run. -/
theorem trace_fee_terminal (x : Sample D) :
    segmentFee (fee0 s sk ready) (stepFee s sk ready)
        (segmentLive (live0 s sk ready) (nextLive s sk ready)) (2^25) x = actual s sk x := by
  rw [actual, s.run_compressions (extend D ∅ x.2) .sign (sk, x.1)]
  exact Cuts.terminal_fee (L := CYCLE_LIMIT) ready (runOpen s sk) (runState s sk)
    (runBlocks s sk) (runBlocks_mono s sk) x

/-- `hdom` of `setupTrace_of_segments` (`7.8.3.5`, CERT.3.2.8) for the concrete trace. -/
theorem dominates_7_8_3_5 (x : Sample D) :
    actual s sk x ≤
      segmentFee (fee0 s sk ready) (stepFee s sk ready)
        (segmentLive (live0 s sk ready) (nextLive s sk ready)) (2^25) x :=
  (trace_fee_terminal s sk ready x).ge

/-- `hguard` of `setupTrace_of_segments` for the concrete trace. -/
theorem trace_guard (i : ℕ) (x : Sample D) (j : Level)
    (h : segmentLive (live0 s sk ready) (nextLive s sk ready) i x = some j) :
    i + 2^21 * j.val < 2^25 :=
  Cuts.guard (L := CYCLE_LIMIT) ready (runOpen s sk) (runState s sk) i x j h

/-- A live cut of the concrete trace is a `ready` state of the unfinished run. -/
theorem trace_cut_ready (i : ℕ) (x : Sample D) (j : Level)
    (h : segmentLive (live0 s sk ready) (nextLive s sk ready) i x = some j) :
    cutTime s sk ready i x < CYCLE_LIMIT ∧ runOpen s sk x (cutTime s sk ready i x) ∧
      ready x i j.val (runState s sk x (cutTime s sk ready i x)) :=
  Cuts.cut_ready (Cuts.segment_status (L := CYCLE_LIMIT) ready (runOpen s sk) (runState s sk)
    x i j h)

#print axioms Cuts.cutAt_spec
#print axioms Cuts.cutAt_succ
#print axioms Cuts.status_some
#print axioms Cuts.status_of_le
#print axioms Cuts.status_terminal
#print axioms Cuts.cut_ready
#print axioms Cuts.cut_mono
#print axioms Cuts.segment_status
#print axioms Cuts.segment_fee
#print axioms Cuts.terminal_fee
#print axioms Cuts.guard
#print axioms runBlocks_mono
#print axioms trace_fee_terminal
#print axioms dominates_7_8_3_5
#print axioms trace_guard
#print axioms trace_cut_ready

end
end Alias29.U2752.LogCap.Price
