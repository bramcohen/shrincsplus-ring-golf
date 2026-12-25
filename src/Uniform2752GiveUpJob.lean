import Uniform2752GiveUpRates

/-! Section 3.2. A concrete `CandidateJob`: `locked`, `keep` and `ready` are DEFINED, and eight of the
nine facts of `Uniform2752GiveUpRates` are PROVED.  The coordinates that a visit may read are a
parameter of the candidate (`foot`), as `Route.query` is in `RefreshExample2752`.

* `lockedOf foot fs`  = the seed query together with the coordinates `foot f.1` of every failed
  place `f ∈ fs`;
* `keepOf foot fs a`  = `lockedOf foot fs` together with every coordinate outside the `foot` of the
  place that the digest `a` selects (nothing outside the footprint of the selected visit is redrawn
  again, and nothing selected leaves the locked set);
* `ready n k fs x`    = `fs.length + k = 26 ∧ n ≤ 2^25`.

`Reach` holds what is still assumed about the visit, nothing else:
1. `foot`         the data;
2. `outside`      a visit at place `p` reads outside the message family only inside `foot p`
                  (for any salt and digest) and only inside the table `D`;
3. `family`       main's `Loop.VisitReads` at every hash (for every digest and place, a visit reads
                  from the message family only entries already revealed), which also gives
                  `LocalStep` through `Loop.local_loop`; it is stronger than the former `Reads`,
                  which asked this only for the selected place at the actual digest;
4. `fresh_visit`  a freshly selected place that fails on the frame is covered by a `FreshRetry.Visit`.

PROVED from `Reach`, with no further hypothesis: `seed_locked`, `safe`, `grow`, `ready_start`,
`ready_next`, `ready_length`, `move_covers`, `fresh_covers`.  `fresh_visit` is the one fact that is
passed through.  For `gives_up_tail`, `sub` and `covers` hold by the choice `tableOf s m mark visit
:= pool s ∪ footprint (seeded ..)` of the table, and `loc` follows from `Loop.local_loop` and
`family`; `gives_up_job` needs only `Loaded s m` and a `Reach`. -/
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

/-- The seed query and the footprints of the failed places stay in place. -/
def lockedOf (foot : Digest.Place → Set D) (fs : History Digest.Place) : Set D :=
  {d | d.val = seed s} ∪ {d | ∃ f ∈ fs, d ∈ foot f.1}

/-- A fresh digest also keeps every coordinate outside the footprint of the place it selects. -/
def keepOf (foot : Digest.Place → Set D) (fs : History Digest.Place) (a : BitVec 256) : Set D :=
  lockedOf s foot fs ∪ {d | ∀ p, Digest.select mark fs a = some p → d ∉ foot p}

/-- What is still assumed about the visit. -/
structure Reach where
  foot : Digest.Place → Set D
  outside : ∀ (salt : Salt) (a : BitVec 256) (p : Digest.Place) (q : Query),
    q ∈ footprint (liftM (visit salt a p) : OracleComp World (Stage ⊕ Out)) →
    q ∉ Set.range (message s) → ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ foot p
  family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h
  fresh_visit : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    fs.length + (k+1) = 26 → n + 1 ≤ 2^25 → ∀ a p, Digest.select mark fs a = some p →
    ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedOf s foot fs) x (a, w)) = 1 →
          v.fails w

variable {s m mark visit}

theorem mem_locked_seed (foot : Digest.Place → Set D) (fs : History Digest.Place) {q : Query}
    (hq : q ∈ D) (e : q = seed s) : (⟨q, hq⟩ : D) ∈ lockedOf s foot fs :=
  Set.mem_union_left _ e

theorem mem_locked_foot (foot : Digest.Place → Set D) {fs : History Digest.Place}
    {f : Digest.Place × Stage} (hf : f ∈ fs) {d : D} (hd : d ∈ foot f.1) :
    d ∈ lockedOf s foot fs :=
  Set.mem_union_right _ ⟨f, hf, hd⟩

/-- A skip names its selector as empty. -/
theorem step_skip_sel {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .skip g) :
    J.select fs (h (msg (nonce base top n) m)) = none ∧ g = fs := by
  unfold Uniform2752.Loop.step at e
  cases hs : J.select fs (h (msg (nonce base top n) m)) with
  | none =>
    simp only [hs] at e
    exact ⟨rfl, (Decision.skip.inj e).symm⟩
  | some p =>
    simp only [hs] at e
    split at e <;> cases e

/-- A retry names the selected place and the failed stage. -/
theorem step_retry_sel {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .retry g) :
    ∃ p st, J.select fs (h (msg (nonce base top n) m)) = some p ∧ g = (p, st) :: fs := by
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
      exact ⟨p, st, rfl, (Decision.retry.inj e).symm⟩
    · simp only [hv] at e
      cases e

/-- The table shows the current salt answer, and the base salt is that of the hidden table. -/
theorem table_current (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (y : RetryPrefix.Env D (2^25)) :
    baseOf s (RetryPrefix.table s y) = baseOf s (extend D ∅ y.1) ∧
    RetryPrefix.table s y (msg (nonce (baseOf s (RetryPrefix.table s y)) (2^25) n) m) =
      y.2 (Refresh.pos (2^25) n) := by
  have vis : Refresh.Visible s n y (RetryPrefix.table s y) := table_visible len n y
  have base : baseOf s (RetryPrefix.table s y) = baseOf s (extend D ∅ y.1) :=
    congrArg start (vis.outside _ (Refresh.seed_out s))
  refine ⟨base, ?_⟩
  rw [base, nonce_index loaded len _ n hn]
  exact vis.salt (Refresh.pos (2^25) n) (by simp only [Refresh.pos]; omega)

/-- Either the digest selects nothing (a skip), or it selects a place that fails. -/
theorem next_cases (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (x : RetryPrefix.Env D (2^25)) (fs : History Digest.Place) (k j : ℕ) (g : History Digest.Place)
    (next : RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g) :
    (j = k + 1 ∧ g = fs ∧ Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = none) ∨
    (j = k ∧ ∃ p st, Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p ∧
      g = (p, st) :: fs) := by
  obtain ⟨_, cur⟩ := table_current (s := s) (m := m) loaded len hn x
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
    obtain ⟨p, st, hs, hg⟩ := step_retry_sel _ _ _ _ _ _ _ _ e
    rw [cur] at hs
    exact ⟨rfl, p, st, hs, hg⟩

/-- The message-family part of `Covers`, from `Loop.Reads` at the table of the environment. -/
theorem family_part (R : Reach (D := D) s m mark visit) (loaded : Loaded s m) (len : 2^25 ≤ 2^64)
    {n : ℕ} (hn : n < 2^25) (y : RetryPrefix.Env D (2^25)) (fs : History Digest.Place)
    {p : Digest.Place}
    (hsel : Digest.select mark fs (y.2 (Refresh.pos (2^25) n)) = some p) {q : Query}
    (hq : q ∈ footprint (liftM ((job mark visit).visit
      (nonce (baseOf s (extend D ∅ y.1)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p) :
      OracleComp World (Stage ⊕ Out)))
    (hm : q ∈ Set.range (message s)) :
    ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = index s (extend D ∅ y.1) i.val := by
  obtain ⟨base, cur⟩ := table_current (s := s) (m := m) loaded len hn y
  have vis : Refresh.Visible s n y (RetryPrefix.table s y) := table_visible len n y
  have hq' : q ∈ footprint (liftM ((job mark visit).visit
      (nonce (baseOf s (RetryPrefix.table s y)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p) :
      OracleComp World (Stage ⊕ Out)) := by
    rw [base]
    exact hq
  obtain ⟨i, hi, e⟩ := R.family (RetryPrefix.table s y) n hn (y.2 (Refresh.pos (2^25) n)) p q
    hq' hm
  refine ⟨⟨i, by omega⟩, hi, ?_⟩
  have hseed : RetryPrefix.table s y (seed s) = extend D ∅ y.1 (seed s) :=
    vis.outside _ (Refresh.seed_out s)
  rw [e]
  unfold index
  rw [hseed]

variable (R : Reach (D := D) s m mark visit) (loaded : Loaded s m)

/-- The candidate whose `locked`, `keep` and `ready` are defined here. -/
def candidate : CandidateJob s m D mark visit where
  locked := lockedOf s R.foot
  keep := keepOf s mark R.foot
  ready := fun n k fs _ => fs.length + k = 26 ∧ n ≤ 2^25
  seed_locked := fun fs hq => mem_locked_seed R.foot fs hq rfl
  safe := fun fs a d hd => Set.mem_union_left _ hd
  grow := by
    intro fs p st d hd
    rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
    · exact Set.mem_union_left _ h
    · exact mem_locked_foot R.foot (List.mem_cons_of_mem _ hf) hd'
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
    rcases next_cases (s := s) (m := m) (mark := mark) (visit := visit) loaded len hn x fs k j g
      next with ⟨_, hg, hnone⟩ | ⟨_, p0, st, hsome, hg⟩
    · subst g
      refine ⟨fun hq => mem_locked_seed R.foot _ hq rfl, ?_⟩
      intro p hp
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      rw [hnone] at hp'
      cases hp'
    · subst g
      refine ⟨fun hq => mem_locked_seed R.foot _ hq rfl, ?_⟩
      intro p hp q hq
      have hp' : Digest.select mark fs (x.2 (Refresh.pos (2^25) n)) = some p := hp
      have e : p = p0 := Option.some.inj (hp'.symm.trans hsome)
      subst e
      refine ⟨fun hm => family_part R loaded len hn x fs hp' hq hm, fun hnm hq' => ?_⟩
      exact mem_locked_foot R.foot (List.mem_cons_self ..) (R.outside _ _ _ q hq hnm hq')
  fresh_covers := by
    intro n k fs x hr o
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by omega
    have cur := Refresh.current (fun _ => lockedOf s R.foot fs) n x o
    refine ⟨fun hq => Set.mem_union_left _ (mem_locked_seed R.foot fs hq rfl), ?_⟩
    intro p hp q hq
    have hp'' : Digest.select mark fs
        ((Refresh.refresh (fun _ => lockedOf s R.foot fs) n x o).2 (Refresh.pos (2^25) n))
        = some p := hp
    have hp' : Digest.select mark fs o.1 = some p := by
      rw [cur] at hp''
      exact hp''
    refine ⟨fun hm => family_part R loaded len hn _ fs hp'' hq hm, fun hnm hq' => ?_⟩
    have hd := R.outside _ _ _ q hq hnm hq'
    by_cases hl : (⟨q, hq'⟩ : D) ∈ lockedOf s R.foot fs
    · exact Set.mem_union_left _ hl
    · refine Set.mem_union_right _ ?_
      intro hk
      rcases (Set.mem_union _ _ _).1 hk with h1 | h2
      · exact hl h1
      · exact h2 p hp' hd
  fresh_visit := fun n k fs x hr a p hp hu =>
    R.fresh_visit n k fs x hr.1 hr.2 a p hp hu

end

/-- The table: the pool, and everything the seeded loop touches. -/
def tableOf {Out : Type} (s : MachineState) (m : Message) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)) :
    Finset Query :=
  pool s ∪ footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
    OracleComp World (Option Out))

/-- The candidate seeded loop gives up with probability at most `2^-395`, from a `Reach`
and `Loaded s m` alone. -/
theorem gives_up_job {Out : Type} {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (R : Reach (D := tableOf s m mark visit) s m mark visit) (loaded : Loaded s m) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  exact gives_up (candidate R loaded) loaded Finset.subset_union_left Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m s len
      (fun r => Uniform2752.Loop.message_eq loaded r) h (R.family h))

#print axioms candidate
#print axioms gives_up_job
end
end Uniform2752.GiveUp
