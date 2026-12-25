import Uniform2752GiveUpReady
import FreshRetryFrame

/-! STATEMENTS AND PROOFS, NOT BUILT (no toolchain here). Revision of `Uniform2752FreshVisitAvg`; the
old module is not edited, and everything here lives in `Uniform2752.GiveUp.Avg2` so both can coexist.

What is claimed, and what is not.

* `FreshRetry.sumShare < 1825541/10^12`, about 1.83e-6 (`sumShare_bounds`, FreshRetryRows), and NOT
  1.83e-12. The average retry rate 2.4e-11 is the acceptance rate 1.32e-5 times that: it is the same
  event as the pointwise `sumShare` ceiling (see `average_le`, lines 38 to 66 of FreshRetry2752), not a larger one.
  So the two numbers are NOT in conflict, and unsatisfiability of the pointwise form is NOT shown.
* Structurally a selected unused place shares no row with a failed run: `excludes`, `blocked`, `used`
  (Uniform2752DigestRates) keep it off the failed places, provided `foot f st` is what the run of the
  failed visit read up to its stop. It can fail only for a worst-case `foot` that locks rows the run
  never examined; that is a property of the chosen `foot`, not of the pointwise statement.
* `FreshVisitAvg` has the rate as a FUNCTION of the history length, `rate : ℕ → ℚ` applied to
  `fs.length`, and is the mean of `retried` (rational valued) exactly as `Access.resample` (its `law`
  hypothesis) and `PaidRatesTight.joint_retry` consume it. `FreshRetry.ceiling` is the instance that
  the paid chain needs (below `ceiling fs.length`); `1/10^10` follows from `FreshRetry.ceiling_retry`
  and suffices for the give-up leaf only (`FreshVisitAvg.flat`).
* `FreshVisitPointwise.avg`: pointwise gives the average at `FreshRetry.ceiling` (by `frame_le`).
* `rates_avg`, `moves_avg`, `gives_up_avg`: the give-up leaf from the average at `1/10^10`, on a job
  `RunJobAvg` (the fields of `RunJob` without `fresh_visit`). `gives_up_strong_avg` ties it to
  `lockedRun` and `ReadyStrong`.

GAPS (honest). (1) `RunJobAvg` for the strong candidate is a HYPOTHESIS here: `candidate_strong` is
built from a `Gate`, whose field `fresh_visit` is the pointwise statement; the other fields need only
`sep`, `inBase`, `family` but the existing lemmas (`Gate.good_table`, `Gate.good_free`,
`family_part_gate`) take a whole `Gate`. Splitting `Gate` is not done here. (2) The paid chain
(`joint_retry`) is not re-proved from `FreshVisitAvg`; only the shape of the hypothesis is matched
(mean of `retried` at rate `ceiling fs.length`). (3) A `FreshRetry.Visit` is not built from
`FootAvoidsFailed`. (4) `Refresh.Fresh D` is used as `BitVec 256 × (D → BitVec 256)` by unfolding. -/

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

/-- `retried` takes the values `1` and `0`. -/
theorem retried_cases {H : Type} (d : Decision H) : retried d = 1 ∨ retried d = 0 := by
  cases d <;> simp [retried]

/-- The rational mean of `retried` is the probability of `retried = 1`. -/
theorem mean_eq_pr {Ω H : Type} [Fintype Ω] [Nonempty Ω] (f : BitVec 256 × Ω → Decision H) :
    ((𝔼 o, retried (f o) : ℚ) : ℝ) = pr (fun o => retried (f o) = 1) := by
  rw [← FreshRetry.frame_mean f]
  unfold pr
  refine Finset.expect_congr rfl fun o _ => ?_
  rcases retried_cases (f o) with h | h
  · rw [if_pos h, h]
    exact Rat.cast_one
  · have hn : ¬ retried (f o) = 1 := by rw [h]; norm_num
    rw [if_neg hn, h]
    exact Rat.cast_zero

section
variable {Out : Type} (s : MachineState) {D : Finset Query} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- Current `Gate.fresh_visit`: pointwise in `(a, w)`, for a fixed selected unused place. -/
def FreshVisitPointwise (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

/-- The average of the comparison frame's retry, taken on the digest `a` and the redraw `w` (uniform),
at every strongly ready table, is at most `rate` of the history length. This is the mean of
`retried` as `Access.resample` (`law`) and `joint_retry` have it. -/
def FreshVisitAvg (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) (rate : ℕ → ℚ) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    (𝔼 o : Refresh.Fresh D,
      retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o))
      ≤ rate fs.length

/-- The usable form of the footprint condition: at every strongly ready table, the footprint of a
selected unused place, at every stage, is disjoint from the footprint of every FAILED entry of the
history. (`lockedRun` also contains `base` and the seed query; those are separate, see
`disjoint_lockedRun_of_failed`.) -/
def FootAvoidsFailed (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ f ∈ fs, ∀ st : Stage, Disjoint (foot p st) (foot f.1 f.2)

variable {s mark visit}

/-- A smaller rate on histories of length below 26 (the ready ones) is stronger. -/
theorem FreshVisitAvg.mono_ready {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {r r' : ℕ → ℚ}
    (h : FreshVisitAvg s mark visit lost base foot r) (hr : ∀ j, j < 26 → r j ≤ r' j) :
    FreshVisitAvg s mark visit lost base foot r' :=
  fun n k fs x hx =>
    (h n k fs x hx).trans (hr _ (readyStrong_length s mark visit _ hx))

/-- The average at `FreshRetry.ceiling` gives `1/10^10`, by `FreshRetry.ceiling_retry`. This is the
rate the give-up leaf asks for; it is NOT enough for the paid chain. -/
theorem FreshVisitAvg.flat {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (h : FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling) :
    FreshVisitAvg s mark visit lost base foot (fun _ => 1/10^10) :=
  h.mono_ready fun j hj => (FreshRetry.ceiling_retry hj).trans (by norm_num)

/-- The same statement as a probability: `retried = 1` has probability at most `rate`. -/
theorem FreshVisitAvg.pr_le {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {rate : ℕ → ℚ}
    (h : FreshVisitAvg s mark visit lost base foot rate)
    (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25))
    (hx : ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x) :
    pr (fun o : Refresh.Fresh D =>
      retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o) = 1)
      ≤ ((rate fs.length : ℚ) : ℝ) := by
  have e := mean_eq_pr (fun o : BitVec 256 × (D → BitVec 256) =>
    Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o)
  exact e.symm.le.trans (Rat.cast_le.mpr (h n k fs x hx))

/-- Disjointness from the failed feet gives disjointness from `lockedRun`, once `foot p st` also
misses `base` and the seed query. -/
theorem disjoint_lockedRun_of_failed {base : Set D} {foot : Digest.Place → Stage → Set D}
    {fs : History Digest.Place} {p : Digest.Place} {st : Stage}
    (hb : Disjoint (foot p st) base) (hs : ∀ d ∈ foot p st, d.val ≠ seed s)
    (hf : ∀ f ∈ fs, Disjoint (foot p st) (foot f.1 f.2)) :
    Disjoint (foot p st) (lockedRun s base foot fs) := by
  refine Set.disjoint_left.2 fun d hd hl => ?_
  unfold lockedRun at hl
  rcases hl with (hl | hl) | ⟨f, hf', hl⟩
  · exact Set.disjoint_left.1 hb hd hl
  · exact hs d hd hl
  · exact Set.disjoint_left.1 (hf f hf') hd hl

end

section
variable {Out : Type} (s : MachineState) (m : Message) (D : Finset Query)
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- `RunJob` without `fresh_visit`; the retry rate comes from an average (`rates_avg`). -/
structure RunJobAvg where
  locked : History Digest.Place → Set D
  keep : History Digest.Place → BitVec 256 → Set D
  ready : ℕ → ℕ → History Digest.Place → RetryPrefix.Env D (2^25) → Prop
  seed_locked : ∀ fs, Refresh.Kept (locked fs) (seed s)
  safe : ∀ fs a, locked fs ⊆ keep fs a
  grow : ∀ fs p st, locked fs ⊆ locked ((p, st) :: fs)
  ready_next : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
    RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
      ready n j g x
  ready_length : ∀ n k fs x, ready (n+1) (k+1) fs x → fs.length < 26
  move_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
    RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
      Refresh.RunCovers (job mark visit) s n fs x (locked g) (RetryPrefix.table s x)
  fresh_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ o : Refresh.Fresh D,
    Refresh.RunCovers (job mark visit) s n fs (Refresh.refresh (fun _ => locked fs) n x o)
      (locked fs ∪ (keep fs o.1)ᶜ)
      (Refresh.prefixHash s n (Refresh.refresh (fun _ => locked fs) n x o))

variable {s m D mark visit}

def RunJobAvg.access (cj : RunJobAvg s m D mark visit) :
    RetryPrefix.Access (History Digest.Place) (RetryPrefix.Env D (2^25)) where
  ready := cj.ready
  free := fun r _ fs x y => Refresh.Free (cj.locked fs) r x y

/-- Forget `fresh_visit`. -/
def RunJobAvg.ofRunJob (cj : RunJob s m D mark visit) : RunJobAvg s m D mark visit where
  locked := cj.locked
  keep := cj.keep
  ready := cj.ready
  seed_locked := cj.seed_locked
  safe := cj.safe
  grow := cj.grow
  ready_next := cj.ready_next
  ready_length := cj.ready_length
  move_covers := cj.move_covers
  fresh_covers := cj.fresh_covers

private theorem skipped_frame_avg {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (job mark visit) s n fs locked x (a, w)) =
      if Digest.select mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
  cases e : Digest.select mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

private theorem selected_frame_avg {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256)
    (h : retried (Refresh.frame (job mark visit) s n fs locked x (a, w)) = 1) :
    ∃ p, Digest.select mark fs a = some p := by
  cases e : Digest.select mark fs a with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    simp only [Refresh.frame, Refresh.attempt, Refresh.current, job, e] at h
    simp [retried] at h

private theorem skip_mass_avg (fs : History Digest.Place) (hj : fs.length < 26) :
    (𝔼 o : Refresh.Fresh D, ((if Digest.select mark fs o.1 = none then (1 : ℚ) else 0 : ℚ) : ℝ)) ≤
      ((1 - 1/120000 : ℚ) : ℝ) := by
  have pointwise (a : BitVec 256) :
      ((if Digest.select mark fs a = none then (1 : ℚ) else 0 : ℚ) : ℝ) =
        1 - (if ∃ p, Digest.select mark fs a = some p then (1 : ℝ) else 0) := by
    cases e : Digest.select mark fs a <;> simp [e]
  have c1 : ((1/120000 : ℚ) : ℝ) ≤ (Digest.floor fs.length : ℝ) :=
    Rat.cast_le.mpr (Digest.floors.1.trans (Digest.floors.2.1.trans (Digest.floor_le hj)))
  have c2 := Digest.non_skip mark fs
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [pointwise, Fintype.expect_const, Finset.expect_sub_distrib]
  rw [Rat.cast_sub, Rat.cast_one]
  unfold pr at c2
  beta_reduce at c2
  refine le_trans (le_of_eq ?_) (sub_le_sub_left (c1.trans c2) 1)
  congr!


theorem moves_avg (cj : RunJobAvg s m D mark visit) (loaded : Loaded s m) :
    (cj.access).Moves (RetryPrefix.attempt (job mark visit) m s D (2^25)) (2^25) 26 := by
  have len : (2^25 : ℕ) ≤ 2^64 := by decide +kernel
  intro n hn k hk fs x ready j g next
  refine ⟨cj.ready_next n k fs x ready j g next, fun y same => ?_⟩
  have same' : Refresh.Free (cj.locked g) n x y := same
  have grown : cj.locked fs ⊆ cj.locked g := by
    generalize hd : RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x = d at next
    cases next with
    | skip _ =>
      have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
          (RetryPrefix.table s x) n fs = .skip _ := hd
      have eq := skip_shape _ _ _ _ _ _ _ _ e
      subst eq
      exact Set.Subset.rfl
    | retry _ =>
      have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
          (RetryPrefix.table s x) n fs = .retry _ := hd
      obtain ⟨p, st, rfl⟩ := retry_shape _ _ _ _ _ _ _ _ e
      exact cj.grow fs p st
  refine ⟨Refresh.Free.previous same' grown, ?_⟩
  exact Refresh.Free.step_run same' (table_visible len n x) (table_visible len n y)
    (cj.move_covers n k fs x ready j g next) loaded len hn


/-- The two local rates at every ready history. The retry half takes the average (`avg`) in place of
`fresh_visit`. -/
theorem rates_avg (cj : RunJobAvg s m D mark visit) (loaded : Loaded s m)
    (avg : ∀ n k (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      cj.ready (n+1) (k+1) fs x →
      (𝔼 o : Refresh.Fresh D,
        retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o)) ≤ 1/10^10) :
    (cj.access).Rates (RetryPrefix.attempt (job mark visit) m s D (2^25)) (2^25) 26
      (1 - 1/120000) (1/10^10) := by
  have len : (2^25 : ℕ) ≤ 2^64 := by decide +kernel
  refine RetryPrefix.Access.resample (Ω := Refresh.Fresh D)
    (fun n _ fs x o => Refresh.refresh (cj.keep fs) n x o)
    (fun n _ k _ fs G => Refresh.refreshMean (cj.keep fs) n G)
    (fun n _ k _ fs x _ o => Refresh.refreshFree (cj.safe fs) n x o) ?_
  intro n hn k hk fs x ready
  have eq (o : Refresh.Fresh D) :
      RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs (Refresh.refresh (cj.keep fs) n x o) =
        Refresh.frame (job mark visit) s n fs (cj.locked fs) x o := by
    refine Eq.trans ?_ (Refresh.eqFrame_run (cj.safe fs)
      (table_visible len n (Refresh.refresh (cj.keep fs) n x o))
      (cj.fresh_covers n k fs x ready o) loaded len hn)
    rfl
  have hj := cj.ready_length n k fs x ready
  constructor
  · calc (𝔼 o : Refresh.Fresh D, (skipped (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs
            (Refresh.refresh (cj.keep fs) n x o)) : ℝ))
        = 𝔼 o : Refresh.Fresh D, ((if Digest.select mark fs o.1 = none then (1 : ℚ) else 0 : ℚ) : ℝ) := by
          refine Finset.expect_congr rfl fun o _ => ?_
          rw [eq o]
          exact congrArg (fun q : ℚ => (q : ℝ)) (skipped_frame_avg fs _ x o.1 o.2)
      _ ≤ _ := skip_mass_avg fs hj
  · calc (𝔼 o : Refresh.Fresh D, (retried (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs
            (Refresh.refresh (cj.keep fs) n x o)) : ℝ))
        = 𝔼 o : Refresh.Fresh D, (retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℝ) :=
          Finset.expect_congr rfl fun o _ => by rw [eq o]
      _ = ((𝔼 o : Refresh.Fresh D, retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℚ) : ℝ) :=
          FreshRetry.frame_mean _
      _ ≤ ((1/10^10 : ℚ) : ℝ) := Rat.cast_le.mpr (avg n k fs x ready)

/-- Give-up from the average at the rate `1/10^10`. -/
theorem gives_up_avg (cj : RunJobAvg s m D mark visit) (loaded : Loaded s m)
    (sub : pool s ⊆ D)
    (covers : footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
      OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (RetryPrefix.driver (job mark visit) m s (2^25)) h)
    (ready_start : ∀ x, cj.ready (2^25) 26 [] x)
    (avg : ∀ n k (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      cj.ready (n+1) (k+1) fs x →
      (𝔼 o : Refresh.Fresh D,
        retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o)) ≤ 1/10^10) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  RetryPrefix.gives_up_tail (a := cj.access) (job mark visit) m s sub covers loc
    (moves_avg cj loaded) (rates_avg cj loaded avg) (by norm_num) (le_refl _) (by norm_num)
    (le_refl _) ready_start

/-- Give-up for a job whose `locked` is `lockedRun` and whose `ready` is `ReadyStrong`, from
`FreshVisitAvg` at ANY rate that is at most `1/10^10` on histories shorter than 26, for instance
`FreshRetry.ceiling` (by `FreshRetry.ceiling_retry`). -/
theorem gives_up_strong_avg {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {rate : ℕ → ℚ}
    (cj : RunJobAvg s m D mark visit) (loaded : Loaded s m) (sub : pool s ⊆ D)
    (covers : footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
      OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (RetryPrefix.driver (job mark visit) m s (2^25)) h)
    (ready_start : ∀ x, cj.ready (2^25) 26 [] x)
    (hlocked : ∀ fs, cj.locked fs = lockedRun s base foot fs)
    (hready : ∀ n k fs x, cj.ready n k fs x ↔
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x)
    (h : FreshVisitAvg s mark visit lost base foot rate)
    (small : ∀ j, j < 26 → rate j ≤ 1/10^10) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  refine gives_up_avg cj loaded sub covers loc ready_start ?_
  intro n k fs x hr
  have hr' := (hready _ _ _ _).1 hr
  rw [hlocked fs]
  exact (h n k fs x hr').trans (small _ (cj.ready_length n k fs x hr))

/-- The pointwise statement gives the average at `FreshRetry.ceiling`, by `FreshRetry.frame_le`. -/
theorem FreshVisitPointwise.avg {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (h : FreshVisitPointwise s mark visit lost base foot) :
    FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling := by
  intro n k fs x hr
  exact FreshRetry.frame_le (S := Digest.select mark fs) (used := Digest.used fs)
    (frame := fun o : BitVec 256 × (D → BitVec 256) =>
      Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o)
    (Digest.acceptance_le mark fs) (Digest.reuse_le mark fs)
    (fun a w hw => selected_frame_avg fs _ x a w hw)
    (fun a p hp hu => h n k fs x hr a p hp hu)

/-- The current gate field gives the average at the ceiling. -/
theorem Gate.fresh_avg {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} (G : Gate s mark visit lost base foot) :
    FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling :=
  FreshVisitPointwise.avg G.fresh_visit

end

#print axioms retried_cases
#print axioms mean_eq_pr
#print axioms FreshVisitAvg.mono_ready
#print axioms FreshVisitAvg.flat
#print axioms FreshVisitAvg.pr_le
#print axioms disjoint_lockedRun_of_failed
#print axioms moves_avg
#print axioms rates_avg
#print axioms gives_up_avg
#print axioms gives_up_strong_avg
#print axioms FreshVisitPointwise.avg
#print axioms Gate.fresh_avg
end
end Avg2
end Uniform2752.GiveUp
