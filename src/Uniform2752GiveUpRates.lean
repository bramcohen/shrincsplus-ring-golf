import RetryPrefixEvent2752
import RefreshFrame2752
import RefreshWire2752
import FreshRetryFrame
import Uniform2752DigestRates

/-! Section 3.2, the averaged give-up route for the candidate loop.

Built only from the pull-request modules `Refresh2752`, `RefreshWire2752`, `RefreshFrame2752`
(eqFrame), `RetryPrefix2752` (Access, Moves, Rates, resample), `RetryPrefixEvent2752`
(gives_up_tail), `FreshRetry2752`/`FreshRetryFrame` (frame_le, ceiling_retry) and
`Uniform2752DigestRates` (select, non_skip, acceptance_le, reuse_le, floor_le).

The candidate job has `select := Digest.select mark` and an abstract screened visit `visit`.
`Access` has `free r k fs x y := Refresh.Free (locked fs) r x y`; `ready` is a field.

* `table_visible`: the table `RetryPrefix.table s x` shows every answer that `Visible` asks for.
* `rates` : `Rates (attempt J m s D (2^25)) (2^25) 26 u v` for `u = 1 - 1/120000`,
  `v = 1/10^10`, by `Access.resample` with the refresh `Refresh.refresh (keep fs)`;
  skip from `Digest.non_skip` and `floor_le`, retry from `FreshRetry.frame_le` and
  `ceiling_retry` (26/10^12 ≤ 1/10^10), the actual step is turned into `Refresh.frame` by `eqFrame`.
* `moves` : `Moves` from `Free.previous` and `Free.step`.
* `gives_up` : `gives_up_tail` for the candidate job; `sub`, `covers`, `loc` are its own hypotheses.

ASSUMPTIONS (the fields of `CandidateJob`; nothing else is assumed, and no field is proved here):
`locked`, `keep`, `ready` are DATA chosen by the candidate (protected outside coordinates after a
history, the coordinates a fresh digest keeps, and the history invariant).  Facts about them:
1. `seed_locked`  the seed query is protected after every history;
2. `safe`         protected coordinates are kept by every fresh digest;
3. `grow`         a failure only enlarges the protected set;
4. `ready_start`  every initial environment is ready;
5. `ready_next`   readiness passes to the history that the decision produces;
6. `ready_length` a ready history with `k + 1` slots left has fewer than 26 failures;
7. `move_covers`  the selected visit reads, at the environment itself, only the current or an earlier
                  message answer or a coordinate protected by the next history (Covers);
8. `fresh_covers` the same read condition on the repainted environment, with the coordinates
                  that the fresh digest does not keep counted as redrawn;
9. `fresh_visit`  a freshly selected place that fails on the frame is covered by the four rows of a
                  visit sample (`FreshRetry.Visit`).
Everything else (`Loaded s m`, the table finite set `D`, `pool s ⊆ D`, the footprint cover and
`LocalStep`) stays a hypothesis of the theorem that uses it. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream

/-- The candidate job: the digest selector and an abstract screened visit. -/
def job {Out : Type} (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)) :
    Job Digest.Place Out where
  select := Digest.select mark
  visit := visit

section
variable {Out : Type} (s : MachineState) (m : Message) (D : Finset Query)
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- The facts about the candidate that no theorem supplies; see the header. -/
structure CandidateJob where
  /-- protected outside coordinates after a history of failed visits -/
  locked : History Digest.Place → Set D
  /-- outside coordinates that a fresh digest leaves in place -/
  keep : History Digest.Place → BitVec 256 → Set D
  /-- the history invariant, with the remaining fuel and slots including the current attempt -/
  ready : ℕ → ℕ → History Digest.Place → RetryPrefix.Env D (2^25) → Prop
  /-- the seed query is protected -/
  seed_locked : ∀ fs, Refresh.Kept (locked fs) (seed s)
  /-- a fresh digest keeps everything protected -/
  safe : ∀ fs a, locked fs ⊆ keep fs a
  /-- one more failure only protects more -/
  grow : ∀ fs p st, locked fs ⊆ locked ((p, st) :: fs)
  /-- every initial environment is ready -/
  ready_start : ∀ x, ready (2^25) 26 [] x
  /-- readiness passes to the next history -/
  ready_next : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
    RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
      ready n j g x
  /-- a ready history has used fewer than 26 slots -/
  ready_length : ∀ n k fs x, ready (n+1) (k+1) fs x → fs.length < 26
  /-- the selected visit reads only the current or earlier answers or protected coordinates -/
  move_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
    RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
      Refresh.Covers (job mark visit) s n fs x (locked g)
  /-- the same on the repainted environment, redrawn coordinates counted as free -/
  fresh_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ o : Refresh.Fresh D,
    Refresh.Covers (job mark visit) s n fs (Refresh.refresh (fun _ => locked fs) n x o)
      (locked fs ∪ (keep fs o.1)ᶜ)
  /-- a fresh place that fails on the frame is covered by the rows of a visit sample -/
  fresh_visit : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ a p,
    Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (locked fs) x (a, w)) = 1 → v.fails w

variable {s m D mark visit}

/-- The access structure of the candidate. -/
def CandidateJob.access (cj : CandidateJob s m D mark visit) :
    RetryPrefix.Access (History Digest.Place) (RetryPrefix.Env D (2^25)) where
  ready := cj.ready
  free := fun r _ fs x y => Refresh.Free (cj.locked fs) r x y

private theorem table_visible (len : 2^25 ≤ 2^64) (n : ℕ) (x : RetryPrefix.Env D (2^25)) :
    Refresh.Visible s n x (RetryPrefix.table s x) := by
  have hs : hide s (extend D ∅ x.1) (seed s) = extend D ∅ x.1 (seed s) := by
    apply (hidden s (extend D ∅ x.1)).outside
    exact Refresh.seed_out s
  constructor
  · intro q hq
    unfold RetryPrefix.table
    rw [RetryPrefix.restore_outside len s _ x.2 hq]
    apply (hidden s (extend D ∅ x.1)).outside
    exact hq
  · intro i _
    unfold RetryPrefix.table
    have same : index s (hide s (extend D ∅ x.1)) i.val = index s (extend D ∅ x.1) i.val := by
      unfold index
      rw [hs]
    rw [← same]
    exact RetryPrefix.restore_at len s _ x.2 i

/-- The skip indicator of the comparison frame is that of the digest selector. -/
private theorem skipped_frame {N n : ℕ} [NeZero N] (fs : History Digest.Place) (locked : Set D)
    (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (job mark visit) s n fs locked x (a, w)) =
      if Digest.select mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
  cases e : Digest.select mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

/-- A retry on the frame needs a selected place. -/
private theorem selected_frame {N n : ℕ} [NeZero N] (fs : History Digest.Place) (locked : Set D)
    (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256)
    (h : retried (Refresh.frame (job mark visit) s n fs locked x (a, w)) = 1) :
    ∃ p, Digest.select mark fs a = some p := by
  cases e : Digest.select mark fs a with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    simp only [Refresh.frame, Refresh.attempt, Refresh.current, job, e] at h
    simp [retried] at h

private theorem skip_mass (fs : History Digest.Place) (hj : fs.length < 26) :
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
  have e : (𝔼 a : BitVec 256, (if ∃ p, Digest.select mark fs a = some p then (1 : ℝ) else 0)) =
      pr (fun a => ∃ p, Digest.select mark fs a = some p) := rfl
  rw [e]
  linarith

/-- The two local rates at every ready history, averaged over the fresh draw. -/
theorem rates (cj : CandidateJob s m D mark visit) (loaded : Loaded s m) :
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
    refine Eq.trans ?_ (Refresh.eqFrame (cj.safe fs)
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
          exact congrArg (fun q : ℚ => (q : ℝ)) (skipped_frame fs _ x o.1 o.2)
      _ ≤ _ := skip_mass fs hj
  · have acc := Digest.acceptance_le mark fs
    have reuse := Digest.reuse_le mark fs
    have bound := FreshRetry.frame_le (S := Digest.select mark fs) (used := Digest.used fs)
      (frame := fun o : BitVec 256 × (D → BitVec 256) =>
        Refresh.frame (job mark visit) s n fs (cj.locked fs) x o)
      acc reuse (fun a w h => selected_frame fs _ x a w h)
      (fun a p hp hu => cj.fresh_visit n k fs x ready a p hp hu)
    calc (𝔼 o : Refresh.Fresh D, (retried (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs
            (Refresh.refresh (cj.keep fs) n x o)) : ℝ))
        = 𝔼 o : Refresh.Fresh D, (retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℝ) :=
          Finset.expect_congr rfl fun o _ => by rw [eq o]
      _ = ((𝔼 o : Refresh.Fresh D, retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℚ) : ℝ) :=
          FreshRetry.frame_mean _
      _ ≤ ((1/10^10 : ℚ) : ℝ) :=
          Rat.cast_le.mpr (bound.trans ((FreshRetry.ceiling_retry hj).trans (by norm_num)))

/-- A failure decision names the new history. -/
private theorem retry_shape {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .retry g) :
    ∃ p st, g = (p, st) :: fs := by
  unfold Uniform2752.Loop.step at e
  split at e
  · cases e
  · split at e
    · exact ⟨_, _, (Decision.retry.inj e).symm⟩
    · cases e

/-- A skip keeps the history. -/
private theorem skip_shape {Pl Out' : Type} (J : Job Pl Out') (m : Message) (base : Salt)
    (top : ℕ) (h : Hash) (n : ℕ) (fs g : History Pl)
    (e : Uniform2752.Loop.step J m base top h n fs = .skip g) : g = fs := by
  unfold Uniform2752.Loop.step at e
  split at e
  · exact (Decision.skip.inj e).symm
  · split at e <;> cases e

/-- Later refreshes keep the earlier observations and the decision just made. -/
theorem moves (cj : CandidateJob s m D mark visit) (loaded : Loaded s m) :
    (cj.access).Moves (RetryPrefix.attempt (job mark visit) m s D (2^25)) (2^25) 26 := by
  have len : (2^25 : ℕ) ≤ 2^64 := by decide +kernel
  intro n hn k hk fs x ready j g next
  refine ⟨cj.ready_next n k fs x ready j g next, fun y same => ?_⟩
  have same' : Refresh.Free (cj.locked g) n x y := same
  have grown : cj.locked fs ⊆ cj.locked g := by
    generalize hd : RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x = d at next
    cases next with
    | skip g' =>
      have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
          (RetryPrefix.table s x) n fs = .skip g' := hd
      have eq := skip_shape _ _ _ _ _ _ _ _ e
      subst eq
      exact Set.Subset.rfl
    | retry g' =>
      have e : Uniform2752.Loop.step (job mark visit) m (baseOf s (RetryPrefix.table s x)) (2^25)
          (RetryPrefix.table s x) n fs = .retry g' := hd
      obtain ⟨p, st, rfl⟩ := retry_shape _ _ _ _ _ _ _ _ e
      exact cj.grow fs p st
  refine ⟨Refresh.Free.previous same' grown, ?_⟩
  exact Refresh.Free.step same' (table_visible len n x) (table_visible len n y)
    (cj.move_covers n k fs x ready j g next) loaded len hn

/-- The candidate seeded loop gives up with probability at most `2^-395`. -/
theorem gives_up (cj : CandidateJob s m D mark visit) (loaded : Loaded s m)
    (sub : pool s ⊆ D)
    (covers : footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
      OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (RetryPrefix.driver (job mark visit) m s (2^25)) h) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  RetryPrefix.gives_up_tail (a := cj.access) (job mark visit) m s sub covers loc
    (moves cj loaded) (rates cj loaded) (by norm_num) (le_refl _) (by norm_num) (le_refl _)
    cj.ready_start

#print axioms table_visible
#print axioms rates
#print axioms moves
#print axioms gives_up
end
end
end Uniform2752.GiveUp
