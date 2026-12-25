import Uniform2752FreshVisitAvg2

/-! STATEMENTS AND PROOFS, NOT BUILT (no toolchain here). `Gate` without `fresh_visit`.

`Uniform2752FreshVisitAvg2` (on main) leaves `RunJobAvg` for the strong candidate as a hypothesis
(`hlocked`, `hready` of `gives_up_strong_avg`) because `Gate.good_table`, `Gate.good_free` and
`family_part_gate` take a whole `Gate`. Here:

* `GateCore` = `Gate` minus `fresh_visit` (fields `sep`, `inBase`, `family`, copied verbatim).
* `GateAvg` = `GateCore` plus `fresh_avg : FreshVisitAvg ... rate` (the average form, replacing the
  pointwise `fresh_visit`).
* `GateCore.good_table`, `GateCore.good_free`, `family_part_core`: the same proofs as main's. NONE of
  them uses `fresh_visit`: `good_table` uses `sep`, `good_free` uses `inBase`, `family_part_core`
  uses `family` and `good_table`. Main's `Gate` versions are not reused (a `Gate` cannot be built from
  a `GateCore`: that needs `fresh_visit`), so the proofs are repeated.
* `candidate_strong_avg : RunJobAvg` is `candidate_strong` over `GateCore` without the last field;
  `candidate_strong_avg_locked`, `candidate_strong_avg_ready` are the two hypotheses `hlocked`,
  `hready` of `gives_up_strong_avg`, proved by `rfl`/`Iff.rfl`.
* `gives_up_gate_avg` assembles them with `gives_up_strong_avg`.
* Bridges: `Gate.toCore`, `Gate.toAvg` (`Gate.fresh_avg` of FreshVisitAvg2 supplies the average at
  `FreshRetry.ceiling`).

NOT done: `fresh_avg` (an instance of `FreshVisitAvg`) is not proved for any concrete visit; the
remaining hypotheses of `gives_up_gate_avg` are `sub`, `covers`, `loc`, `ready_start` and `small`, as in
`gives_up_strong_avg`. Nothing is imported beyond main modules; nothing is restated. -/

namespace Uniform2752.GiveUp
namespace Avg2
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
variable {Out : Type} (s : MachineState) {D : Finset Query} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- `Gate` minus `fresh_visit`. -/
structure GateCore (lost : OracleComp HashSpec Bool) (base : Set D) where
  sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s)
  inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), ∀ hq : q ∈ D,
    (⟨q, hq⟩ : D) ∈ base
  family : ∀ h : Hash, evalWithAnswerFn h lost = false →
    Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h

/-- `GateCore` plus the average form of the fresh visit, at a rate that depends on the history length. -/
structure GateAvg (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) (rate : ℕ → ℚ) extends GateCore s mark visit lost base where
  fresh_avg : FreshVisitAvg s mark visit lost base foot rate

variable {s mark visit}

/-- A `Gate` is a `GateCore`. -/
def Gate.toCore {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot) :
    GateCore s mark visit lost base where
  sep := G.sep
  inBase := G.inBase
  family := G.family

/-- A `Gate` is a `GateAvg` at `FreshRetry.ceiling`. -/
def Gate.toAvg {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot) :
    GateAvg s mark visit lost base foot FreshRetry.ceiling where
  toGateCore := Uniform2752.GiveUp.Avg2.Gate.toCore G
  fresh_avg := Uniform2752.GiveUp.Avg2.Gate.fresh_avg G

/-- Same proof as `Gate.good_table`; uses only `sep`. -/
theorem GateCore.good_table {lost : OracleComp HashSpec Bool} {base : Set D}
    (G : GateCore s mark visit lost base)
    (x : RetryPrefix.Env D (2^25)) (gx : evalWithAnswerFn (extend D ∅ x.1) lost = false) :
    evalWithAnswerFn (RetryPrefix.table s x) lost = false := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have vis : Refresh.Visible s 0 x (RetryPrefix.table s x) := table_visible len 0 x
  have e : evalWithAnswerFn (RetryPrefix.table s x) lost =
      evalWithAnswerFn (extend D ∅ x.1) lost :=
    eval_on_footprint lost (fun q hq => vis.outside q (G.sep q hq))
  rw [e]
  exact gx

/-- Same proof as `Gate.good_free`; uses only `inBase`. -/
theorem GateCore.good_free {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : GateCore s mark visit lost base)
    (fs : History Digest.Place) (r : ℕ) (x y : RetryPrefix.Env D (2^25))
    (same : Refresh.Free (lockedRun s base foot fs) r x y)
    (gx : evalWithAnswerFn (extend D ∅ x.1) lost = false) :
    evalWithAnswerFn (extend D ∅ y.1) lost = false := by
  have e : evalWithAnswerFn (extend D ∅ x.1) lost = evalWithAnswerFn (extend D ∅ y.1) lost :=
    eval_on_footprint lost (fun q hq =>
      (same.extend_eq (fun hq' => Set.mem_union_left _ (Set.mem_union_left _
        (G.inBase q hq hq')))).symm)
  rw [← e]
  exact gx

/-- Same proof as `family_part_gate`; uses only `family` and `good_table`. -/
theorem family_part_core {m : Message} {lost : OracleComp HashSpec Bool} {base : Set D}
    (G : GateCore s mark visit lost base)
    (loaded : Loaded s m) (len : 2^25 ≤ 2^64) {n : ℕ} (hn : n < 2^25)
    (y : RetryPrefix.Env D (2^25)) (gy : evalWithAnswerFn (extend D ∅ y.1) lost = false)
    {p : Digest.Place} {h0 : Hash} {q : Query}
    (hq : q ∈ Uniform2752.Asked.calls h0 ((job mark visit).visit
      (nonce (baseOf s (extend D ∅ y.1)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p))
    (hm : q ∈ Set.range (message s)) :
    ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = index s (extend D ∅ y.1) i.val := by
  obtain ⟨base', cur⟩ := table_current (s := s) (m := m) loaded len hn y
  have vis : Refresh.Visible s n y (RetryPrefix.table s y) := table_visible len n y
  have hq0 := Uniform2752.Asked.calls_subset_footprint h0 _ q hq
  have hq' : q ∈ footprint (liftM ((job mark visit).visit
      (nonce (baseOf s (RetryPrefix.table s y)) (2^25) n) (y.2 (Refresh.pos (2^25) n)) p) :
      OracleComp World (Stage ⊕ Out)) := by
    rw [base']
    exact hq0
  obtain ⟨i, hi, e⟩ := G.family (RetryPrefix.table s y) (G.good_table y gy) n hn
    (y.2 (Refresh.pos (2^25) n)) p q hq' hm
  refine ⟨⟨i, by omega⟩, hi, ?_⟩
  have hseed : RetryPrefix.table s y (seed s) = extend D ∅ y.1 (seed s) :=
    vis.outside _ (Refresh.seed_out s)
  rw [e]
  unfold index
  rw [hseed]

end

section
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}
variable (R : RunReach (D := D) s visit) (G : GateCore s mark visit lost R.base)
  (loaded : Loaded s m)

/-- `candidate_strong` over `GateCore`: the same fields, without `fresh_visit`. -/
def candidate_strong_avg : RunJobAvg s m D mark visit where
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
      refine ⟨fun hm => family_part_core G loaded len hn x hr.2.2 hq hm, fun hnm hq' => ?_⟩
      exact mem_lockedRun_foot R.base R.foot (List.mem_cons_self ..)
        (R.outside_fail _ _ _ _ st q hev hq hnm hq')
  fresh_covers := by
    intro n k fs x hr o
    have len : 2^25 ≤ 2^64 := by decide +kernel
    have hn : n < 2^25 := by have := hr.1.2; omega
    have cur := Refresh.current (fun _ => lockedRun s R.base R.foot fs) n x o
    have gy : evalWithAnswerFn
        (extend D ∅ (Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).1) lost =
          false :=
      G.good_free (foot := R.foot) fs _ x _
        (Refresh.refreshFree (fun a => Set.Subset.rfl) n x o) hr.2.2
    refine ⟨fun hq => Set.mem_union_left _ (mem_lockedRun_seed R.base R.foot fs hq rfl), ?_⟩
    intro p hp q hq
    have hp'' : Digest.select mark fs
        ((Refresh.refresh (fun _ => lockedRun s R.base R.foot fs) n x o).2 (Refresh.pos (2^25) n))
        = some p := hp
    have hp' : Digest.select mark fs o.1 = some p := by
      rw [cur] at hp''
      exact hp''
    refine ⟨fun hm => family_part_core G loaded len hn _ gy hq hm, fun hnm hq' => ?_⟩
    have hd : (⟨q, hq'⟩ : D) ∈ R.full p := R.outside_full _ _ _ _ q hq hnm hq'
    by_cases hl : (⟨q, hq'⟩ : D) ∈ lockedRun s R.base R.foot fs
    · exact Set.mem_union_left _ hl
    · refine Set.mem_union_right _ ?_
      intro hk
      rcases (Set.mem_union _ _ _).1 hk with h1 | h2
      · exact hl h1
      · exact h2 p hp' hd

/-- `hlocked` of `gives_up_strong_avg`. -/
theorem candidate_strong_avg_locked (fs : History Digest.Place) :
    (candidate_strong_avg R G loaded).locked fs = lockedRun s R.base R.foot fs := rfl

/-- `hready` of `gives_up_strong_avg`. -/
theorem candidate_strong_avg_ready (n k : ℕ) (fs : History Digest.Place)
    (x : RetryPrefix.Env D (2^25)) :
    (candidate_strong_avg R G loaded).ready n k fs x ↔
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x :=
  Iff.rfl

/-- The give-up bound for the strong candidate from a `GateAvg`: `hlocked`, `hready` are supplied. -/
theorem gives_up_gate_avg {rate : ℕ → ℚ}
    (GA : GateAvg s mark visit lost R.base R.foot rate) (loaded : Loaded s m) (sub : pool s ⊆ D)
    (covers : footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
      OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (RetryPrefix.driver (job mark visit) m s (2^25)) h)
    (ready_start : ∀ x : RetryPrefix.Env D (2^25),
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (2^25) 26 [] x)
    (small : ∀ j, j < 26 → rate j ≤ 1/10^10) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  gives_up_strong_avg (lost := lost) (base := R.base) (foot := R.foot) (rate := rate)
    (candidate_strong_avg R GA.toGateCore loaded) loaded sub covers loc ready_start
    (candidate_strong_avg_locked R GA.toGateCore loaded)
    (candidate_strong_avg_ready R GA.toGateCore loaded) GA.fresh_avg small

end

#print axioms GateCore.good_table
#print axioms GateCore.good_free
#print axioms family_part_core
#print axioms Gate.toCore
#print axioms Gate.toAvg
#print axioms candidate_strong_avg
#print axioms candidate_strong_avg_locked
#print axioms candidate_strong_avg_ready
#print axioms gives_up_gate_avg
end

end Avg2
end Uniform2752.GiveUp
