import Uniform2752GiveUpRun

/-! Section 3.2. What is assumed about the visit, with the footprint of a failed visit taken along
its own run. `foot p stage` is where a visit at `p` that stops at `stage` reads; `full p` covers
every run of a visit at `p`, and is protected only for the fresh redraw. `base` is held fixed from
the start (the key event, for a signer). -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section
variable {Out : Type} (s : MachineState) (m : Message) {D : Finset Query}
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- The base set, the seed query, and the queries of the run of every failed visit. -/
def lockedRun (base : Set D) (foot : Digest.Place → Stage → Set D)
    (fs : History Digest.Place) : Set D :=
  base ∪ {d | d.val = seed s} ∪ {d | ∃ f ∈ fs, d ∈ foot f.1 f.2}

/-- A fresh digest also keeps every coordinate outside the footprint of the place it selects. -/
def keepRun (base : Set D) (foot : Digest.Place → Stage → Set D) (full : Digest.Place → Set D)
    (fs : History Digest.Place) (a : BitVec 256) : Set D :=
  lockedRun s base foot fs ∪ {d | ∀ p, Digest.select mark fs a = some p → d ∉ full p}

/-- What is still assumed about the visit. -/
structure RunReach where
  base : Set D
  foot : Digest.Place → Stage → Set D
  full : Digest.Place → Set D
  /-- a run that stops at `st` calls outside the message family only inside `foot p st` -/
  outside_fail : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (st : Stage)
    (q : Query), evalWithAnswerFn h (visit salt a p) = Sum.inl st →
    q ∈ Uniform2752.Asked.calls h (visit salt a p) → q ∉ Set.range (message s) →
    ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ foot p st
  /-- any run at `p` calls outside the message family only inside `full p` -/
  outside_full : ∀ (h : Hash) (salt : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query),
    q ∈ Uniform2752.Asked.calls h (visit salt a p) → q ∉ Set.range (message s) →
    ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ full p
  family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h
  fresh_visit : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    fs.length + (k+1) = 26 → n + 1 ≤ 2^25 → ∀ a p, Digest.select mark fs a = some p →
    ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s m mark visit}

theorem mem_lockedRun_seed (base : Set D) (foot : Digest.Place → Stage → Set D)
    (fs : History Digest.Place) {q : Query} (hq : q ∈ D) (e : q = seed s) :
    (⟨q, hq⟩ : D) ∈ lockedRun s base foot fs :=
  Set.mem_union_left _ (Set.mem_union_right _ e)

theorem mem_lockedRun_foot (base : Set D) (foot : Digest.Place → Stage → Set D)
    {fs : History Digest.Place} {f : Digest.Place × Stage} (hf : f ∈ fs) {d : D}
    (hd : d ∈ foot f.1 f.2) : d ∈ lockedRun s base foot fs :=
  Set.mem_union_right _ ⟨f, hf, hd⟩

/-- A retry names the selected place, the failed stage, and that the run stopped there. -/
theorem step_retry_run {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .retry g) :
    ∃ p st, J.select fs (h (msg (nonce base top n) m)) = some p ∧
      evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) p) =
        Sum.inl st ∧ g = (p, st) :: fs := by
  unfold Uniform2752.Loop.step at e
  cases hs : J.select fs (h (msg (nonce base top n) m)) with
  | none =>
    simp only [hs] at e
    cases e
  | some p =>
    simp only [hs] at e
    rcases hv : evalWithAnswerFn h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) p)
      with st | b
    · simp only [hv] at e
      exact ⟨p, st, rfl, rfl, (Decision.retry.inj e).symm⟩
    · simp only [hv] at e
      cases e

/-- Either the digest selects nothing, or it selects a place whose run stops at a stage. -/
theorem next_run (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (x : RetryPrefix.Env D (2^25)) (fs : History Digest.Place) (k j : ℕ) (g : History Digest.Place)
    (next : RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g) :
    (j = k + 1 ∧ g = fs ∧ Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = none) ∨
    (j = k ∧ ∃ p st, Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p ∧
      evalWithAnswerFn (RetryPrefix.table s x) ((job mark visit).visit
        (nonce (baseOf s (extend D ∅ x.1)) (2^25) n) (x.2 (Refresh.pos (2^25) n)) p) =
          Sum.inl st ∧ g = (p, st) :: fs) := by
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn x
  generalize hd : RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x = d at next
  cases next with
  | skip _ =>
    left
    have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .skip _ := hd
    obtain ⟨hs, hg⟩ := step_skip_sel _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    exact ⟨rfl, hg, hs⟩
  | retry _ =>
    right
    have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
        (RetryPrefix.table s x) n fs = .retry _ := hd
    obtain ⟨p, st, hs, hv, hg⟩ := step_retry_run _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    rw [cur, base] at hv
    exact ⟨rfl, p, st, hs, hv, hg⟩

/-- The message-family part of the obligation, for any run of the selected visit. -/
theorem family_part_run (R : RunReach (D := D) s mark visit) (loaded : Loaded s m)
    (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25) (y : RetryPrefix.Env D (2^25))
    {p : Digest.Place} {h0 : Hash} {q : Query}
    (hq : q ∈ Uniform2752.Asked.calls h0 ((job mark visit).visit
      (nonce (baseOf s (extend D ∅ y.1)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p))
    (hm : q ∈ Set.range (message s)) :
    ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = index s (extend D ∅ y.1) i.val := by
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn y
  have vis : Refresh.Visible s n y (RetryPrefix.table s y) := table_visible len n y
  have hq0 := Uniform2752.Asked.calls_subset_footprint h0 _ q hq
  have hq' : q ∈ footprint (liftM ((job mark visit).visit
      (nonce (baseOf s (RetryPrefix.table s y)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p) :
      OracleComp World (Stage ⊕ Out)) := by
    rw [base]
    exact hq0
  obtain ⟨i, hi, e⟩ := R.family (RetryPrefix.table s y) n hn (y.2 (Refresh.pos (2^25) n)) p q
    hq' hm
  refine ⟨⟨i, by omega⟩, hi, ?_⟩
  have hseed : RetryPrefix.table s y (seed s) = extend D ∅ y.1 (seed s) :=
    vis.outside _ (Refresh.seed_out s)
  rw [e]
  unfold index
  rw [hseed]

variable (R : RunReach (D := D) s mark visit) (loaded : Loaded s m)

/-- The candidate with the obligations on the run. -/
def candidate_run : RunJob s m D mark visit where
  locked := lockedRun s R.base R.foot
  keep := keepRun s mark R.base R.foot R.full
  ready := fun n k fs _ => fs.length + k = 26 ∧ n ≤ 2^25
  seed_locked := fun fs hq => mem_lockedRun_seed R.base R.foot fs hq rfl
  safe := fun fs a d hd => Set.mem_union_left _ hd
  grow := by
    intro fs p st d hd
    rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
    · exact Set.mem_union_left _ h
    · exact mem_lockedRun_foot R.base R.foot (List.mem_cons_of_mem _ hf) hd'
  ready_start := fun x => ⟨by simp, le_rfl⟩
  ready_next := by
    intro n k fs x hr j g next
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by omega
    rcases next_cases (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g
      next with ⟨hj, hg, _⟩ | ⟨hj, p, st, _, hg⟩
    · subst hj
      subst g
      exact ⟨hr.1, by omega⟩
    · subst hj
      subst g
      exact ⟨by simp only [List.length_cons]; omega, by omega⟩
  ready_length := fun n k fs x hr => by omega
  move_covers := by
    intro n k fs x hr j g next
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by omega
    rcases next_run (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g
      next with ⟨_, hg, hnone⟩ | ⟨_, p0, st, hsome, hev, hg⟩
    · subst g
      refine ⟨fun hq => mem_lockedRun_seed R.base R.foot _ hq rfl, ?_⟩
      intro p hp
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      rw [hnone] at hp'
      cases hp'
    · subst g
      refine ⟨fun hq => mem_lockedRun_seed R.base R.foot _ hq rfl, ?_⟩
      intro p hp q hq
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      have e : p = p0 := Option.some.inj (hp'.symm.trans hsome)
      subst e
      refine ⟨fun hm => family_part_run R loaded len hn x hq hm, fun hnm hq' => ?_⟩
      exact mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
        (R.outside_fail _ _ _ _ st q hev hq hnm hq')
  fresh_covers := by
    intro n k fs x hr o
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by omega
    have cur := Refresh.current (fun _ => lockedRun s R.base R.foot fs) n x o
    refine ⟨fun hq => Set.mem_union_left _ (mem_lockedRun_seed R.base R.foot fs hq rfl), ?_⟩
    intro p hp q hq
    have hp'' : Digest.select mark fs
        ((Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).2 (Refresh.pos (2^25) n))
        = some p := hp
    have hp' : Digest.select mark fs o.1 = some p := by
      rw [cur] at hp''
      exact hp''
    refine ⟨fun hm => family_part_run R loaded len hn _ hq hm, fun hnm hq' => ?_⟩
    have hd := R.outside_full _ _ _ _ q hq hnm hq'
    by_cases hl : (⟨q, hq'⟩ : D) ∈ lockedRun s R.base R.foot fs
    · exact Set.mem_union_left _ hl
    · refine Set.mem_union_right _ ?_
      intro hk
      rcases (Set.mem_union _ _ _).1 hk with h1 | h2
      · exact hl h1
      · exact h2 p hp' hd
  fresh_visit := fun n k fs x hr a p hp hu =>
    R.fresh_visit n k fs x hr.1 hr.2 a p hp hu

end

/-- The candidate seeded loop gives up with probability at most `2^-395`, from a `RunReach` and
`Loaded s m` alone. -/
theorem gives_up_job_run {Out : Type} {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (R : RunReach (D := tableOf s m mark visit) s mark visit) (loaded : Loaded s m) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  exact gives_up_run (candidate_run R loaded) loaded Finset.subset_union_left
    Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m s len
      (fun r => Uniform2752.Loop.message_eq loaded r) h (R.family h))

#print axioms candidate_run
#print axioms gives_up_job_run
end
end Uniform2752.GiveUp
