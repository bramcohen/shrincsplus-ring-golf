import Uniform2752PaidRatesTight
import Uniform2752FreshVisitAvg2

/-! DRAFT (not compiled; no toolchain). `paid` for `histV slots` from the AVERAGE retry rate.

Source: `Uniform2752PaidRatesTight`. Its only use of the pointwise `fresh_visit` is ONE step:
  (P1) `joint_retry`: the `bound` obtained from `FreshRetry.frame_le`, whose last argument is
       `cj.fresh_visit n k st.1 (g, st.2) hr a p hp hu`.
Everything else there (`joint_visit_eq`, `joint_skip`, `paid_of_rates_tight`) uses no pointwise fact,
but each takes `cj : RunJob`, and `RunJob` has the field `fresh_visit`. So the structure is also a
pointwise hypothesis (P2). Here both are removed: the chain is restated for `Avg2.RunJobAvg` (the
fields of `RunJob` without `fresh_visit`; `access2`, `refreshG`, `paid_of_rates` copied, since they
only use `ready`, `locked`, `keep`, `safe`), and (P1) is replaced by `Avg2.FreshVisitAvg ..
FreshRetry.ceiling`, taken at `fs.length` (no `1/10^10`).

The average is stated at `lockedRun s base foot` and `ReadyStrong`; the job is tied to it by
`hlocked` and `hready` (one direction), exactly as in `Avg2.gives_up_strong_avg`. For
`candidate_strong` both are `rfl`.

REMAINING (named): `first` (history empty in the first slot, `Uniform2752FirstSlot.first_of_count`)
is unchanged from `paid_of_rates_tight`. `cost` is the image. Nothing else is assumed.
CONSUMERS: `PaidFacts2`, `moves_run`, `paidFacts2_of` take `RunJob`; for them use
`paid_of_rates_tight_avg_runjob` (a `RunJob` still carries `fresh_visit`, unused). To drop it for
good, `RunJob` should extend `RunJobAvg` (a main-side refactor, not done here). -/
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

section PaidAvg
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-! ### `access2` and `refreshG` for the job without `fresh_visit` -/

def access2Avg (cj : Avg2.RunJobAvg s m D mark visit) :
    Alias29.SignRetry.PaidLoop.Access St (D → BitVec 256) where
  ready n k st g := n ≤ 2^25 ∧ k ≤ 26 ∧ cj.ready n k st.1 (g, st.2)
  free n _ st g g' := Refresh.Free (cj.locked st.1) n (g, st.2) (g', st.2)

def refreshGAvg (cj : Avg2.RunJobAvg s m D mark visit) :
    ℕ → ℕ → St → BitVec 256 → (D → BitVec 256) → (D → BitVec 256) → (D → BitVec 256) :=
  fun _ _ st b g u => Refresh.paint (cj.keep st.1 b) g u

theorem access2Avg_ofRunJob (cj : RunJob s m D mark visit) :
    access2Avg (Avg2.RunJobAvg.ofRunJob cj) = access2 cj := rfl

theorem refreshGAvg_ofRunJob (cj : RunJob s m D mark visit) :
    refreshGAvg (Avg2.RunJobAvg.ofRunJob cj) = refreshG cj := rfl

/-- `paid_of_rates` (Uniform2752PaidFacts2Tape), proof copied; it uses `keep` and `safe` only. -/
theorem paid_of_rates_avg (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots)
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2Avg cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).Prices
        n k st ((Alias29.SignRetry.PaidLoop.Allowance.strictOffers : ℝ) *
          blockRate BUDGET_SIGN ^ 3021005) (blockRate BUDGET_SIGN ^ 2500000))
    (skip : ∀ n k (st : St) (g : D → BitVec 256), (access2Avg cj).ready (n+1) (k+1) st g →
      (𝔼 z : BitVec 256 × (D → BitVec 256), (skipped
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
          n k st z) : ℝ)) ≤ 1 - Alias29.SignRetry.PaidLoop.Allowance.nonSkip slots (k+1))
    (retry : ∀ n k (st : St) (g : D → BitVec 256), (access2Avg cj).ready (n+1) (k+1) st g →
      (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
          n k st z) : ℝ)) ≤ Alias29.SignRetry.PaidLoop.Allowance.retryCap slots (k+1)) :
    (access2Avg cj).Paid (loopAt T mark visit m s D) (histV slots) := by
  refine Alias29.SignRetry.PaidLoop.Access.resample (access2Avg cj) (loopAt T mark visit m s D)
    (histV slots) (refreshGAvg cj) ?_ ?_ ?_
  · intro n k st b G
    exact Refresh.paintMean (cj.keep st.1 b) G
  · intro n k st g _ b u
    exact ⟨(Refresh.paintFree (cj.keep st.1 b) g u).mono (cj.safe st.1 b), fun _ _ => rfl⟩
  · intro n k st g hready
    have hk : k < slots := by have := hready.2.1; omega
    have step := Alias29.SignRetry.PaidLoop.Allowance.history_step (slots := slots) hk
      (cost n k st g hready) (skip n k st g hready) (retry n k st g hready)
    rw [Alias29.SignRetry.PaidLoop.stepPrice, ← Finset.univ_product_univ,
      Finset.expect_product] at step
    exact step

/-! ### Frame facts (private copies in PaidRatesTight) -/

private theorem skipped_frame_avgp {N n : ℕ} [NeZero N] (fs : History Digest.Place)
    (locked : Set D) (x : RetryPrefix.Env D N) (a : BitVec 256) (w : D → BitVec 256) :
    skipped (Refresh.frame (job mark visit) s n fs locked x (a, w)) =
      if Digest.select mark fs a = none then 1 else 0 := by
  simp only [Refresh.frame, Refresh.attempt, Refresh.current, job]
  cases e : Digest.select mark fs a with
  | none => simp [skipped]
  | some p =>
    try simp only []
    split <;> simp [skipped]

/-! ### The joint draw is the comparison frame (uses no pointwise fact) -/

theorem joint_visit_eq_avg (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    {n k : ℕ} (st : St) (g : D → BitVec 256) (hn : n < 2^25)
    (ready : cj.ready (n+1) (k+1) st.1 (g, st.2)) (z : BitVec 256 × (D → BitVec 256)) :
    (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
        n k st z =
      lift (Function.update st.2 (Refresh.pos (2^25) n) z.1)
        (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) := by
  have len : (2^25 : ℕ) ≤ 2^64 := by decide +kernel
  have h1 := visit_eq_attempt T loaded len family
    (Refresh.paint (cj.keep st.1 z.1) g z.2) k hn st z.1
  have h2 : RetryPrefix.attempt (job mark visit) m s D (2^25) n k st.1
      (Refresh.refresh (cj.keep st.1) n (g, st.2) z) =
      Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z := by
    refine Eq.trans ?_ (Refresh.eqFrame_run (cj.safe st.1)
      (table_visible len n (Refresh.refresh (cj.keep st.1) n (g, st.2) z))
      (cj.fresh_covers n k st.1 (g, st.2) ready z) loaded len hn)
    rfl
  exact h1.trans (congrArg (lift _) h2)

/-- `joint_skip`, for the job without `fresh_visit` (same proof). -/
theorem joint_skip_avg (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (slots : ℕ)
    (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (n k : ℕ) (st : St) (g : D → BitVec 256)
    (ready : (access2Avg cj).ready (n+1) (k+1) st g) (first : k + 1 = slots → st.1 = []) :
    (𝔼 z : BitVec 256 × (D → BitVec 256), (skipped
      ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
        n k st z) : ℝ)) ≤
      1 - Alias29.SignRetry.PaidLoop.Allowance.nonSkip slots (k+1) := by
  obtain ⟨hn', hk', hr⟩ := ready
  have hn : n < 2^25 := by omega
  have hj := cj.ready_length n k st.1 (g, st.2) hr
  have e : ∀ z : BitVec 256 × (D → BitVec 256),
      (skipped ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D)
        (refreshGAvg cj) g).visit n k st z) : ℝ) =
      (skipped (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
    fun z => by rw [joint_visit_eq_avg cj T loaded family st g hn hr z, skipped_lift]
  refine le_trans (le_of_eq (Finset.expect_congr rfl fun z _ => e z)) ?_
  refine le_trans (Uniform2752.Digest.skip_le mark st.1
    (fun z => Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) ?_) ?_
  · intro a p hp w
    rw [skipped_frame_avgp st.1 (cj.locked st.1) (g, st.2) a w, hp]
    simp
  · rw [Rat.cast_sub, Rat.cast_one]
    linarith [nonSkip_le_floor slots (k+1) st.1 hj first]

/-! ### The retry rate from the average (the replaced step P1) -/

variable {lost : OracleComp HashSpec Bool} {base : Set D}
  {foot : Digest.Place → Stage → Set D}

/-- `joint_retry` from `FreshVisitAvg` at `FreshRetry.ceiling`. REPLACES (P1): the `bound` of
`PaidRatesTight.joint_retry` (`FreshRetry.frame_le` fed by `cj.fresh_visit`) is now the average
`avg n k st.1 (g, st.2)` at the history length `st.1.length`; the rest of the chain is as before:
`frame_mean` to rationals, `ceiling_le_retryCap` (`ceiling fs.length <= retryCap`). -/
theorem joint_retry_avg (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (slots : ℕ)
    (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (hlocked : ∀ fs, cj.locked fs = lockedRun s base foot fs)
    (hready : ∀ n k fs x, cj.ready n k fs x →
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x)
    (avg : Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling)
    (n k : ℕ) (st : St) (g : D → BitVec 256)
    (ready : (access2Avg cj).ready (n+1) (k+1) st g) (first : k + 1 = slots → st.1 = []) :
    (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
      ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
        n k st z) : ℝ)) ≤
      Alias29.SignRetry.PaidLoop.Allowance.retryCap slots (k+1) := by
  obtain ⟨hn', hk', hr⟩ := ready
  have hn : n < 2^25 := by omega
  have hj := cj.ready_length n k st.1 (g, st.2) hr
  have e : ∀ z : BitVec 256 × (D → BitVec 256),
      (retried ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D)
        (refreshGAvg cj) g).visit n k st z) : ℝ) =
      (retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
    fun z => by rw [joint_visit_eq_avg cj T loaded family st g hn hr z, retried_lift]
  have bound : (𝔼 z : BitVec 256 × (D → BitVec 256),
      retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℚ) ≤
      FreshRetry.ceiling st.1.length := by
    rw [hlocked st.1]
    exact avg n k st.1 (g, st.2) (hready _ _ _ _ hr)
  calc (𝔼 z : BitVec 256 × (D → BitVec 256), (retried
        ((Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).visit
          n k st z) : ℝ))
      = 𝔼 z : BitVec 256 × (D → BitVec 256),
          (retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℝ) :=
        Finset.expect_congr rfl fun z _ => e z
    _ = ((𝔼 z : BitVec 256 × (D → BitVec 256),
          retried (Refresh.frame (job mark visit) s n st.1 (cj.locked st.1) (g, st.2) z) : ℚ) : ℝ) :=
        FreshRetry.frame_mean _
    _ ≤ ((FreshRetry.ceiling st.1.length : ℚ) : ℝ) := Rat.cast_le.mpr bound
    _ ≤ _ := ceiling_le_retryCap slots (k+1) st.1 hj first

/-- `paid` for `histV slots` from `cost`, `loaded`, `family`, the average at the ceiling (and
`first`, unchanged). No pointwise hypothesis, and no `fresh_visit` field. -/
theorem paid_of_rates_tight_avg (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (first : ∀ n (st : St) (g : D → BitVec 256),
      (access2Avg cj).ready (n+1) slots st g → st.1 = [])
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2Avg cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).Prices
        n k st ((Alias29.SignRetry.PaidLoop.Allowance.strictOffers : ℝ) *
          blockRate BUDGET_SIGN ^ 3021005) (blockRate BUDGET_SIGN ^ 2500000))
    (hlocked : ∀ fs, cj.locked fs = lockedRun s base foot fs)
    (hready : ∀ n k fs x, cj.ready n k fs x →
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x)
    (avg : Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling) :
    (access2Avg cj).Paid (loopAt T mark visit m s D) (histV slots) :=
  paid_of_rates_avg cj T slots hslots cost
    (fun n k st g ready => joint_skip_avg cj T slots loaded family n k st g ready
      (fun h => first n st g (by rw [← h]; exact ready)))
    (fun n k st g ready => joint_retry_avg cj T slots loaded family hlocked hready avg n k st g
      ready (fun h => first n st g (by rw [← h]; exact ready)))

/-- The same for a `RunJob` (the form `PaidFacts2` and `paidFacts2_of` consume). The `fresh_visit`
field of `cj` is not used. -/
theorem paid_of_rates_tight_avg_runjob (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (first : ∀ n (st : St) (g : D → BitVec 256),
      (access2 cj).ready (n+1) slots st g → st.1 = [])
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2 cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshG cj) g).Prices
        n k st ((Alias29.SignRetry.PaidLoop.Allowance.strictOffers : ℝ) *
          blockRate BUDGET_SIGN ^ 3021005) (blockRate BUDGET_SIGN ^ 2500000))
    (hlocked : ∀ fs, cj.locked fs = lockedRun s base foot fs)
    (hready : ∀ n k fs x, cj.ready n k fs x →
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x)
    (avg : Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling) :
    (access2 cj).Paid (loopAt T mark visit m s D) (histV slots) :=
  paid_of_rates_tight_avg (Avg2.RunJobAvg.ofRunJob cj) T slots hslots loaded family first cost
    hlocked hready avg

#print axioms paid_of_rates_avg
#print axioms joint_visit_eq_avg
#print axioms joint_skip_avg
#print axioms joint_retry_avg
#print axioms paid_of_rates_tight_avg
#print axioms paid_of_rates_tight_avg_runjob
end PaidAvg
end
end Uniform2752.GiveUp
