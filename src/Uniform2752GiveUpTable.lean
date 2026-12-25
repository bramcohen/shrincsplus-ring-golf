import Uniform2752GiveUpSigning

/-! Section 3.2. `RunReach` with the two outside fields asked only at the tables that the proofs
instantiate. `outside_fail` is used at `RetryPrefix.table s x`, for the visit that the environment
`x` selects, and `outside_full` at `Refresh.prefixHash s n z` for the environment `z` that a refresh
produces; neither is needed at an arbitrary hash. `family` stays at every hash because
`Loop.local_loop` (the `loc` premise of `gives_up`) asks `VisitReads` at every hash. -/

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

/-- `RunReach` with the outside fields asked at the tables of the environments only. -/
structure TableReach where
  base : Set D
  foot : Digest.Place → Stage → Set D
  full : Digest.Place → Set D
  outside_fail : ∀ n : ℕ, n < 2^25 → ∀ (x : RetryPrefix.Env D (2^25)) (p : Digest.Place)
    (st : Stage) (q : Query),
    evalWithAnswerFn (RetryPrefix.table s x)
      (visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n) (x.2 (Refresh.pos (2^25) n)) p) =
        Sum.inl st →
    q ∈ Uniform2752.Asked.calls (RetryPrefix.table s x)
      (visit (nonce (baseOf s (extend D ∅ x.1)) (2^25) n) (x.2 (Refresh.pos (2^25) n)) p) →
    q ∉ Set.range (message s) → ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ foot p st
  outside_full : ∀ n : ℕ, n < 2^25 → ∀ (z : RetryPrefix.Env D (2^25)) (p : Digest.Place)
    (q : Query),
    q ∈ Uniform2752.Asked.calls (Refresh.prefixHash s n z)
      (visit (nonce (baseOf s (extend D ∅ z.1)) (2^25) n) (z.2 (Refresh.pos (2^25) n)) p) →
    q ∉ Set.range (message s) → ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ full p
  family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h
  fresh_visit : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    fs.length + (k+1) = 26 → n + 1 ≤ 2^25 → ∀ a p, Digest.select mark fs a = some p →
    ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s m mark visit}

/-- The strong form gives the weak form. -/
def RunReach.toTable (R : RunReach (D := D) s mark visit) : TableReach (D := D) s mark visit where
  base := R.base
  foot := R.foot
  full := R.full
  outside_fail := fun n _ x p st q hv hq hnm hq' =>
    R.outside_fail _ _ _ p st q hv hq hnm hq'
  outside_full := fun n _ z p q hq hnm hq' => R.outside_full _ _ _ p q hq hnm hq'
  family := R.family
  fresh_visit := R.fresh_visit

/-- The message-family part of the obligation, for any run of the selected visit. -/
theorem family_part_table (fam : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (y : RetryPrefix.Env D (2^25)) {p : Digest.Place} {h0 : Hash} {q : Query}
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
  obtain ⟨i, hi, e⟩ := fam (RetryPrefix.table s y) n hn (y.2 (Refresh.pos (2^25) n)) p q hq' hm
  refine ⟨⟨i, by omega⟩, hi, ?_⟩
  have hseed : RetryPrefix.table s y (seed s) = extend D ∅ y.1 (seed s) :=
    vis.outside _ (Refresh.seed_out s)
  rw [e]
  unfold index
  rw [hseed]

variable (R : TableReach (D := D) s mark visit) (loaded : Loaded s m)

/-- The candidate with the weakened outside fields. -/
def candidate_table : RunJob s m D mark visit where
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
      refine ⟨fun hm => family_part_table R.family loaded len hn x hq hm, fun hnm hq' => ?_⟩
      exact mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
        (R.outside_fail n hn x _ st q hev hq hnm hq')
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
    refine ⟨fun hm => family_part_table R.family loaded len hn _ hq hm, fun hnm hq' => ?_⟩
    have hd := R.outside_full n hn _ _ q hq hnm hq'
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

theorem gives_up_job_table {Out : Type} {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (R : TableReach (D := tableOf s m mark visit) s mark visit) (loaded : Loaded s m) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  exact gives_up_run (candidate_table R loaded) loaded Finset.subset_union_left
    Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m s len
      (fun r => Uniform2752.Loop.message_eq loaded r) h (R.family h))

#print axioms candidate_table
#print axioms gives_up_job_table
end
end Uniform2752.GiveUp
