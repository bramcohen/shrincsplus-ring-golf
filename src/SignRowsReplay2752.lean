import SignGiveUpCover2752
import SignRowsStages2752
import Uniform2752GiveUpRates

/-!
The replay half of `RowsCover2752` (`docs/reduction/SignerGiveUpCover2752.md`): on the comparison
frame, a shared place at stratum `i` can fail only at a stage `≤ i`.

* `frame_retry`: a retry on the frame is a selected place whose visit, run on the frame tape,
  stops at a stage.
* `frame_lock`: the frame tape agrees with the table on every locked non-message coordinate.
* `established_mem`: each record of a ready history was made by a visit that, at the table,
  stopped at the recorded stage.
* `shared_fails_low`: under (I1) (`visit = compose`), (I2) at the table for the record's upper
  stages, and (I4) in its two parts (a stage's success flag is fixed by its own address, the carry
  it passes down by the next lower address), a shared place that stops on the frame stops at a
  stage `≤` its stratum.
-/
set_option autoImplicit false

namespace Uniform2752.GiveUp
namespace Phys
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf)
open Uniform2752.SignRows (idx Shares shared_upper Within within_agree within_mono Stages)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
attribute [local irreducible] footprint seed message index stream

variable {D : Finset Query}

/-- The queries of a set of table coordinates. -/
def liftD (A : Set D) : Set Query := {q | ∃ h : q ∈ D, (⟨q, h⟩ : D) ∈ A}

theorem liftD_mono {A B : Set D} (h : A ⊆ B) : liftD A ⊆ liftD B :=
  fun _ ⟨hq, ha⟩ => ⟨hq, h ha⟩

/-- The tape the comparison frame runs the visit on. -/
def frameTape (s : MachineState) (n : ℕ) (L : Set D) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (w : D → BitVec 256) : Hash :=
  Refresh.prefixHash s n (Refresh.refresh (fun _ => L) n x (a, w))

/-- The frame tape agrees with the table on locked coordinates outside the message family. -/
theorem frame_lock (s : MachineState) (n : ℕ) (L : Set D) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (w : D → BitVec 256) :
    ∀ q ∈ liftD L, q ∉ Set.range (message s) →
      RetryPrefix.table s x q = frameTape s n L x a w q := by
  intro q ⟨hq, hl⟩ hm
  have len : (2^25 : ℕ) ≤ 2^64 := by decide
  rw [(table_visible (s := s) len n x).outside q hm, frameTape,
    (Refresh.prefix_visible len s n _).outside q hm]
  simp only [extend, Refresh.refresh, Refresh.paint, dif_pos hq, if_pos hl]

section
variable {Out : Type} (s : MachineState) (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- A retry on the frame is a selected place stopping at a stage on the frame tape. -/
theorem frame_retry {n : ℕ} {fs : History Digest.Place} {L : Set D} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {w : D → BitVec 256}
    (h : retried (Refresh.frame (jobPhys mark visit) s n fs L x (a, w)) = 1) :
    ∃ p st, selectPhys mark fs a = some p ∧
      evalWithAnswerFn (frameTape s n L x a w)
        (visit (nonce (baseOf s (extend D ∅ (Refresh.refresh (fun _ => L) n x (a, w)).1)) (2^25) n)
          a p) = Sum.inl st := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, jobPhys] at h
  cases e : selectPhys mark fs a with
  | none => simp [e, retried] at h
  | some p =>
    simp only [e] at h
    cases ev : evalWithAnswerFn (frameTape s n L x a w)
        (visit (nonce (baseOf s (extend D ∅ (Refresh.refresh (fun _ => L) n x (a, w)).1)) (2^25) n)
          a p) with
    | inl st => exact ⟨p, st, rfl, ev⟩
    | inr o =>
      exfalso
      unfold frameTape at ev
      simp only [Nat.reducePow] at ev
      simp [ev, retried] at h

/-- Each record of an established history stopped there at the table. -/
theorem established_mem {r : ℕ} {x : RetryPrefix.Env D (2^25)} :
    ∀ {fs : History Digest.Place}, EstablishedPhys s mark visit r fs x → ∀ f ∈ fs,
      ∃ sa a', evalWithAnswerFn (RetryPrefix.table s x) (visit sa a' f.1) = Sum.inl f.2
  | [], _, f, hf => absurd hf (List.not_mem_nil)
  | g :: older, h, f, hf => by
    obtain ⟨⟨n', _, _, _, ev⟩, rest⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨_, _, ev⟩
    · exact established_mem rest f hf
end

/-! ### Replay on general tapes -/

section
variable {O Out : Type} {S S' : Stages O Out} {p q : Digest.Place} {L : Set Query} {g h : Hash}

theorem failed {T : Stages O Out} {t : Hash} {p : Digest.Place} {st : Stage}
    (e : T.outcome t p = Sum.inl st) :
    (idx st = 3 → (T.r3 t p).2.1 = false) ∧
      (idx st = 2 → (T.r3 t p).2.1 = true ∧ (T.r2 t p).2.1 = false) ∧
      (idx st = 1 → (T.r3 t p).2.1 = true ∧ (T.r2 t p).2.1 = true ∧ (T.r1 t p).2.1 = false) := by
  unfold Stages.outcome at e
  by_cases a3 : (T.r3 t p).2.1 = true
  · by_cases a2 : (T.r2 t p).2.1 = true
    · by_cases a1 : (T.r1 t p).2.1 = true
      · rw [if_pos a3, if_pos a2, if_pos a1] at e
        split at e
        · cases e
        · cases e
          exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩
      · rw [if_pos a3, if_pos a2, if_neg a1] at e
        cases e
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨a3, a2, by simpa using a1⟩⟩
    · rw [if_pos a3, if_neg a2] at e
      cases e
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨a3, by simpa using a2⟩,
        fun h => absurd h (by decide)⟩
  · rw [if_neg a3] at e
    cases e
    exact ⟨fun _ => by simpa using a3, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩

/-! Lemma C replays the success flag (`.2.1`) of a stage and the carry (`.2.2`) it passes down,
each from its own address hypothesis: the flag of stage `k` from `αₖ`, the carry out of stage `k`
from `α_{k-1}` (it reads the lower marked leaf). Never the whole program. -/

theorem rep3ok (e : ∀ c ∈ L, h c = g c)
    (a3 : ∀ t : Hash, (evalWithAnswerFn t (S.s3 p)).2.1 = (evalWithAnswerFn t (S'.s3 q)).2.1)
    (w3 : Within L h (S'.s3 q)) : (S.r3 g p).2.1 = (S'.r3 h q).2.1 := by
  unfold Stages.r3
  rw [a3 g, ← (within_agree e _ w3).1]

theorem rep3c (e : ∀ c ∈ L, h c = g c)
    (c3 : ∀ t : Hash, (evalWithAnswerFn t (S.s3 p)).2.2 = (evalWithAnswerFn t (S'.s3 q)).2.2)
    (w3 : Within L h (S'.s3 q)) : (S.r3 g p).2.2 = (S'.r3 h q).2.2 := by
  unfold Stages.r3
  rw [c3 g, ← (within_agree e _ w3).1]

theorem rep2ok (e : ∀ c ∈ L, h c = g c)
    (c3 : ∀ t : Hash, (evalWithAnswerFn t (S.s3 p)).2.2 = (evalWithAnswerFn t (S'.s3 q)).2.2)
    (a2 : ∀ (t : Hash) o, (evalWithAnswerFn t (S.s2 p o)).2.1 = (evalWithAnswerFn t (S'.s2 q o)).2.1)
    (w3 : Within L h (S'.s3 q)) (w2 : Within L h (S'.s2 q (S'.r3 h q).2.2)) :
    (S.r2 g p).2.1 = (S'.r2 h q).2.1 := by
  unfold Stages.r2
  rw [rep3c e c3 w3, a2 g, ← (within_agree e _ w2).1]

theorem rep2c (e : ∀ c ∈ L, h c = g c)
    (c3 : ∀ t : Hash, (evalWithAnswerFn t (S.s3 p)).2.2 = (evalWithAnswerFn t (S'.s3 q)).2.2)
    (c2 : ∀ (t : Hash) o, (evalWithAnswerFn t (S.s2 p o)).2.2 = (evalWithAnswerFn t (S'.s2 q o)).2.2)
    (w3 : Within L h (S'.s3 q)) (w2 : Within L h (S'.s2 q (S'.r3 h q).2.2)) :
    (S.r2 g p).2.2 = (S'.r2 h q).2.2 := by
  unfold Stages.r2
  rw [rep3c e c3 w3, c2 g, ← (within_agree e _ w2).1]

theorem rep1ok (e : ∀ c ∈ L, h c = g c)
    (c3 : ∀ t : Hash, (evalWithAnswerFn t (S.s3 p)).2.2 = (evalWithAnswerFn t (S'.s3 q)).2.2)
    (c2 : ∀ (t : Hash) o, (evalWithAnswerFn t (S.s2 p o)).2.2 = (evalWithAnswerFn t (S'.s2 q o)).2.2)
    (a1 : ∀ (t : Hash) o, (evalWithAnswerFn t (S.s1 p o)).2.1 = (evalWithAnswerFn t (S'.s1 q o)).2.1)
    (w3 : Within L h (S'.s3 q)) (w2 : Within L h (S'.s2 q (S'.r3 h q).2.2))
    (w1 : Within L h (S'.s1 q (S'.r2 h q).2.2)) :
    (S.r1 g p).2.1 = (S'.r1 h q).2.1 := by
  unfold Stages.r1
  rw [rep2c e c3 c2 w3 w2, a1 g, ← (within_agree e _ w1).1]
end

/-! ### A shared place stops only in its fresh tail -/

section
variable {O Out : Type} (s : MachineState) (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
  (S : Salt → BitVec 256 → Stages O Out) (C : Set D) (R : ℕ → Digest.Place → Set D)

/-- The image facts the replay uses. -/
structure ReplayFacts : Prop where
  /-- (I1) the visit is the paid path -/
  compose : ∀ sa a p, visit sa a p = (S sa a).compose p
  /-- (I4), the success flag: on a common tape, the flag of HT stage `k` is fixed by `αₖ` and the
  incoming carry -/
  ok3 : ∀ sa a sa' a' p q, Shares 3 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.1 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.1
  ok2 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.1
  ok1 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s1 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s1 q o)).2.1
  /-- (I4), the carry: the carry out of HT stage `k` reads the lower marked leaf, so it is fixed by
  `α_{k-1}` (and the incoming carry), not by `αₖ` -/
  carry3 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.2 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.2
  carry2 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.2 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.2
  /-- (I2) at the table: an HT stage queries only its own and upper regions and `C` -/
  loc3 : ∀ (x : RetryPrefix.Env D (2^25)) sa a q,
    Within (liftD (C ∪ R 3 q)) (RetryPrefix.table s x) ((S sa a).s3 q)
  loc2 : ∀ (x : RetryPrefix.Env D (2^25)) sa a q o,
    Within (liftD (C ∪ R 3 q ∪ R 2 q)) (RetryPrefix.table s x) ((S sa a).s2 q o)
  loc1 : ∀ (x : RetryPrefix.Env D (2^25)) sa a q o,
    Within (liftD (C ∪ R 3 q ∪ R 2 q ∪ R 1 q)) (RetryPrefix.table s x) ((S sa a).s1 q o)
  /-- no locked coordinate is a message answer -/
  noMsgC : ∀ d ∈ C, d.val ∉ Set.range (message s)
  noMsgR : ∀ k p, ∀ d ∈ R k p, d.val ∉ Set.range (message s)

variable {s mark visit S C R}

theorem lock_noMsg (rf : ReplayFacts s visit S C R) (fs : History Digest.Place) :
    ∀ q ∈ liftD (lockedRun s C (footPhys C R) fs), q ∉ Set.range (message s) := by
  rintro q ⟨hq, hl⟩
  unfold lockedRun at hl
  rcases hl with (hl | hl) | ⟨f, _, hl⟩
  · exact rf.noMsgC _ hl
  · have e : q = seed s := hl
    subst e
    exact Refresh.seed_out s
  · rcases hl with hl | ⟨k, _, _, hd⟩
    · exact rf.noMsgC _ hl
    · exact rf.noMsgR k f.1 _ hd

theorem foot_locked {fs : History Digest.Place} {f : Digest.Place × Stage} (hf : f ∈ fs) {k : ℕ}
    (hk : idx f.2 ≤ k) (hk3 : k ≤ 3) :
    R k f.1 ⊆ lockedRun s C (footPhys C R) fs :=
  fun _ hd => .inr ⟨f, hf, .inr ⟨k, hk, hk3, hd⟩⟩

theorem c_locked {fs : History Digest.Place} : C ⊆ lockedRun s C (footPhys C R) fs :=
  fun _ hd => .inl (.inl hd)

/-- **A shared place stops only in its fresh tail.** -/
theorem shared_fails_low (rf : ReplayFacts s visit S C R) {n k : ℕ} {fs : History Digest.Place}
    {x : RetryPrefix.Env D (2^25)} {good : RetryPrefix.Env D (2^25) → Prop}
    {r : ℕ} (ready : ReadyPhys s mark visit good r k fs x) {a : BitVec 256} {p : Digest.Place}
    (sel : selectPhys mark fs a = some p) {i : ℕ}
    (st : Uniform2752.PhysSelect.stratum fs p = some i) (sa : Salt) (w : D → BitVec 256)
    {stage : Stage}
    (stop : (S sa a).outcome (frameTape s n (lockedRun s C (footPhys C R) fs) x a w) p =
      Sum.inl stage) :
    idx stage ≤ i := by
  set Lk := lockedRun s C (footPhys C R) fs
  set g := frameTape s n Lk x a w
  set t := RetryPrefix.table s x
  obtain ⟨lt, f, hf, le, sh⟩ := shared_upper (selectPhys_some sel).2 st
  obtain ⟨sa', a', ev⟩ := established_mem s mark visit ready.2.1 f hf
  rw [rf.compose, Stages.compose_eval] at ev
  obtain ⟨k3, k2, k1⟩ := Stages.passed _ ev
  have e : ∀ c ∈ liftD Lk, t c = g c := fun c hc => frame_lock s n Lk x a w c hc
    (lock_noMsg rf fs c hc)
  have w3 : Within (liftD Lk) t ((S sa' a').s3 f.1) :=
    within_mono (liftD_mono (Set.union_subset c_locked (foot_locked hf (by omega) le_rfl)))
      _ (rf.loc3 x sa' a' f.1)
  obtain ⟨f3, f2, f1⟩ := failed stop
  by_contra big
  have stage_cases : idx stage = 3 ∨ idx stage = 2 ∨ idx stage = 1 := by
    cases stage <;> simp [idx] at big ⊢
  rcases stage_cases with h3 | h2 | h1
  · have := f3 h3
    rw [rep3ok e (rf.ok3 sa a sa' a' p f.1 (sh 3 lt)) w3, k3 (by omega)] at this
    cases this
  · have w2 : Within (liftD Lk) t ((S sa' a').s2 f.1 ((S sa' a').r3 t f.1).2.2) :=
      within_mono (liftD_mono (Set.union_subset (Set.union_subset c_locked
        (foot_locked hf (by omega) le_rfl)) (foot_locked hf (by omega) (by omega)))) _
        (rf.loc2 x sa' a' f.1 _)
    have := (f2 h2).2
    rw [rep2ok e (rf.carry3 sa a sa' a' p f.1 (sh 2 (by omega)))
      (rf.ok2 sa a sa' a' p f.1 (sh 2 (by omega))) w3 w2, k2 (by omega)] at this
    cases this
  · have w2 : Within (liftD Lk) t ((S sa' a').s2 f.1 ((S sa' a').r3 t f.1).2.2) :=
      within_mono (liftD_mono (Set.union_subset (Set.union_subset c_locked
        (foot_locked hf (by omega) le_rfl)) (foot_locked hf (by omega) (by omega)))) _
        (rf.loc2 x sa' a' f.1 _)
    have w1 : Within (liftD Lk) t ((S sa' a').s1 f.1 ((S sa' a').r2 t f.1).2.2) :=
      within_mono (liftD_mono (Set.union_subset (Set.union_subset (Set.union_subset c_locked
        (foot_locked hf (by omega) le_rfl)) (foot_locked hf (by omega) (by omega)))
        (foot_locked hf (by omega) (by omega)))) _ (rf.loc1 x sa' a' f.1 _)
    have := (f1 h1).2.2
    rw [rep1ok e (rf.carry3 sa a sa' a' p f.1 (sh 2 (by omega)))
      (rf.carry2 sa a sa' a' p f.1 (sh 1 (by omega))) (rf.ok1 sa a sa' a' p f.1 (sh 1 (by omega)))
      w3 w2 w1, k1 (by omega)] at this
    cases this
end

#print axioms frame_lock
#print axioms frame_retry
#print axioms established_mem
#print axioms shared_fails_low

end
end Phys
end Uniform2752.GiveUp
