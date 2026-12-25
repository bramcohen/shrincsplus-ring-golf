import Uniform2752GiveUpSigning

/-! Section 3.2. `RunReach` with the two outside fields asked only at the tables that the proofs
instantiate. `outside_fail` is used at `RetryPrefix.table s x`, for the visit that the environment
`x` selects, and `outside_full` at `Refresh.prefixHash s n z` for the environment `z` that a refresh
produces; neither is needed at an arbitrary hash. `family` and `fresh_visit` are `Gate` fields (GiveUpReady): `family` is asked at every hash only
in the ungated case (`lost := pure false`), where `Loop.local_loop` needs it. -/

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

variable {s m mark visit}

/-- The strong form gives the weak form. -/
def RunReach.toTable (R : RunReach (D := D) s visit) : TableReach (D := D) s visit where
  base := R.base
  foot := R.foot
  full := R.full
  outside_fail := fun n _ x p st q hv hq hnm hq' =>
    R.outside_fail _ _ _ p st q hv hq hnm hq'
  outside_full := fun n _ z p q hq hnm hq' => R.outside_full _ _ _ p q hq hnm hq'

variable {lost : OracleComp HashSpec Bool}
variable (R : TableReach (D := D) s visit) (G : Gate s mark visit lost R.base R.foot)
  (loaded : Loaded s m)

/-- The candidate with the weakened outside fields. -/
def candidate_table : RunJob s m D mark visit where
  locked := lockedRun s R.base R.foot
  keep := keepRun s mark R.base R.foot R.full
  ready := ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
  seed_locked := fun fs hq => mem_lockedRun_seed R.base R.foot fs hq rfl
  safe := fun fs a d hd => Set.mem_union_left _ hd
  grow := by
    intro fs p st d hd
    rcases (Set.mem_union _ _ _).1 hd with h | ⟨f, hf, hd'⟩
    · exact Set.mem_union_left _ h
    · exact mem_lockedRun_foot R.base R.foot (List.mem_cons_of_mem _ hf) hd'
  ready_next := fun n k fs x hr j g next =>
    readyStrong_next s m mark visit loaded _ hr next
  ready_length := fun n k fs x hr => readyStrong_length s mark visit _ hr
  move_covers := by
    intro n k fs x hr j g next
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by have := hr.1.2; omega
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
      refine ⟨fun hm => family_part_gate G loaded len hn x hr.2.2 hq hm, fun hnm hq' => ?_⟩
      exact mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
        (R.outside_fail n hn x _ st q hev hq hnm hq')
  fresh_covers := by
    intro n k fs x hr o
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by have := hr.1.2; omega
    have cur := Refresh.current (fun _ => lockedRun s R.base R.foot fs) n x o
    have gy : evalWithAnswerFn
        (extend D ∅ (Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).1) lost =
          false :=
      G.good_free fs _ x _ (Refresh.refreshFree (fun a => Set.Subset.rfl) n x o) hr.2.2
    refine ⟨fun hq => Set.mem_union_left _ (mem_lockedRun_seed R.base R.foot fs hq rfl), ?_⟩
    intro p hp q hq
    have hp'' : Digest.select mark fs
        ((Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).2 (Refresh.pos (2^25) n))
        = some p := hp
    have hp' : Digest.select mark fs o.1 = some p := by
      rw [cur] at hp''
      exact hp''
    refine ⟨fun hm => family_part_gate G loaded len hn _ gy hq hm, fun hnm hq' => ?_⟩
    have hd := R.outside_full n hn _ _ q hq hnm hq'
    by_cases hl : (⟨q, hq'⟩ : D) ∈ lockedRun s R.base R.foot fs
    · exact Set.mem_union_left _ hl
    · refine Set.mem_union_right _ ?_
      intro hk
      rcases (Set.mem_union _ _ _).1 hk with h1 | h2
      · exact hl h1
      · exact h2 p hp' hd
  fresh_visit := fun n k fs x hr a p hp hu => G.fresh_visit n k fs x hr a p hp hu

end

theorem gives_up_job_table {Out : Type} {s : MachineState} {m : Message} {mark : Digest.Mark}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    (R : TableReach (D := tableOf s m mark visit) s visit)
    (G : Gate s mark visit (pure false : OracleComp HashSpec Bool) R.base R.foot)
    (loaded : Loaded s m) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have nolost (h : Hash) : evalWithAnswerFn h (pure false : OracleComp HashSpec Bool) = false := by
    simp [evalWithAnswerFn_pure]
  exact gives_up_run (candidate_table R G loaded) loaded Finset.subset_union_left
    Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m s len
      (fun r => Uniform2752.Loop.message_eq loaded r) h (G.family h (nolost h)))
    (fun x => by first | exact readyStrong_start s mark visit _ x (nolost _) | exact ⟨⟨by simp, le_rfl⟩, trivial, nolost _⟩ | (dsimp only [candidate_table]; exact ⟨⟨by simp, le_rfl⟩, trivial, nolost _⟩))

#print axioms candidate_table
#print axioms gives_up_job_table
end
end Uniform2752.GiveUp
