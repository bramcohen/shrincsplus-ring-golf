import Uniform2752GiveUpJob
import Uniform2752RunFrame

/-! Section 3.2. The give-up leaf with the address obligation on the run that happens.

`Uniform2752GiveUpRates` and `Uniform2752GiveUpJob` lock the footprint of every failed visit. A
visit that stops at its first failing stage never read the rows of the later stages, so those rows
are locked but not examined, and a later fresh place that shares one of them fails on the frame for
every redraw: facts 7 and 9 cannot both hold. Here a failed visit locks only the queries of its own
run, `foot p stage`; the footprint `full p` of a fresh place is protected only for the redraw.

* `RunJob` : `CandidateJob` with `RunCovers` (the calls of the selected run under the hash of the
  table) in `move_covers` and `fresh_covers`;
* `rates_run`, `moves_run`, `gives_up_run` : the same proofs with `eqFrame_run`, `Free.step_run`;
* `RunReach` (next module), `Gate`, `candidate_strong`, `gives_up_job_gate` (GiveUpReady): what is
  assumed about the visit. `ready_start` is not a field of `RunJob`: it is an argument of
  `gives_up_run` (it cannot hold at every `x` once `ready` records the key event). -/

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
variable {Out : Type} (s : MachineState) (m : Message) (D : Finset Query)
  (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- The facts about the candidate, with the address obligations on the run. -/
structure RunJob where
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
  /-- the run of the selected visit under the hash of the table calls only the current or earlier
  answers or protected coordinates -/
  move_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
    RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
      Refresh.RunCovers (job mark visit) s n fs x (locked g) (RetryPrefix.table s x)
  /-- the same on the repainted environment, under its comparison hash -/
  fresh_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ o : Refresh.Fresh D,
    Refresh.RunCovers (job mark visit) s n fs (Refresh.refresh (fun _ => locked fs) n x o)
      (locked fs ∪ (keep fs o.1)ᶜ)
      (Refresh.prefixHash s n (Refresh.refresh (fun _ => locked fs) n x o))
  fresh_visit : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ a p,
    Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (locked fs) x (a, w)) = 1 → v.fails w

variable {s m D mark visit}

def RunJob.access (cj : RunJob s m D mark visit) :
    RetryPrefix.Access (History Digest.Place) (RetryPrefix.Env D (2^25)) where
  ready := cj.ready
  free := fun r _ fs x y => Refresh.Free (cj.locked fs) r x y

private theorem skipped_frame_run {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (job mark visit) s n fs locked x (a, w)) =
      if Digest.select mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
  cases e : Digest.select mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

private theorem selected_frame_run {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256)
    (h : retried (Refresh.frame (job mark visit) s n fs locked x (a, w)) = 1) :
    ∃ p, Digest.select mark fs a = some p := by
  cases e : Digest.select mark fs a with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    simp only [Refresh.frame, Refresh.attempt, Refresh.current, job, e] at h
    simp [retried] at h

private theorem skip_mass_run (fs : History Digest.Place) (hj : fs.length < 26) :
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

theorem rates_run (cj : RunJob s m D mark visit) (loaded : Loaded s m) :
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
          exact congrArg (fun q : ℚ => (q : ℝ)) (skipped_frame_run fs _ x o.1 o.2)
      _ ≤ _ := skip_mass_run fs hj
  · have acc := Digest.acceptance_le mark fs
    have reuse := Digest.reuse_le mark fs
    have bound := FreshRetry.frame_le (S := Digest.select mark fs) (used := Digest.used fs)
      (frame := fun o : BitVec 256 × (D → BitVec 256) =>
        Refresh.frame (job mark visit) s n fs (cj.locked fs) x o)
      acc reuse (fun a w h => selected_frame_run fs _ x a w h)
      (fun a p hp hu => cj.fresh_visit n k fs x ready a p hp hu)
    calc (𝔼 o : Refresh.Fresh D, (retried (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs
            (Refresh.refresh (cj.keep fs) n x o)) : ℝ))
        = 𝔼 o : Refresh.Fresh D, (retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℝ) :=
          Finset.expect_congr rfl fun o _ => by rw [eq o]
      _ = ((𝔼 o : Refresh.Fresh D, retried (Refresh.frame (job mark visit) s n fs (cj.locked fs) x o) : ℚ) : ℝ) :=
          FreshRetry.frame_mean _
      _ ≤ ((1/10^10 : ℚ) : ℝ) :=
          Rat.cast_le.mpr (bound.trans ((FreshRetry.ceiling_retry hj).trans (by norm_num)))

theorem moves_run (cj : RunJob s m D mark visit) (loaded : Loaded s m) :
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

theorem gives_up_run (cj : RunJob s m D mark visit) (loaded : Loaded s m)
    (sub : pool s ⊆ D)
    (covers : footprint (liftM (RetryPrefix.seeded (job mark visit) m s (2^25) 26) :
      OracleComp World (Option Out)) ⊆ D)
    (loc : ∀ h, LocalStep s (2^25) 26 (RetryPrefix.driver (job mark visit) m s (2^25)) h)
    (ready_start : ∀ x, cj.ready (2^25) 26 [] x) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m s (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) :=
  RetryPrefix.gives_up_tail (a := cj.access) (job mark visit) m s sub covers loc
    (moves_run cj loaded) (rates_run cj loaded) (by norm_num) (le_refl _) (by norm_num) (le_refl _)
    ready_start

end

#print axioms rates_run
#print axioms moves_run
#print axioms gives_up_run
end
end Uniform2752.GiveUp
