import Uniform2752MachineTransfer
import Uniform2754FinalGame21

/-! # The machine transfer at the actual machine

`Uniform2752MachineTransfer` proves the algebra of §2 of
`docs/reduction/Uniform2754WorkerThreeMachine.md` with the win chance, the reward and the
trial left free. Here they are the actual ones of §1 and §2:

* the win chance is `InstallGame.withKey (machinePrograms s) adv Q` on the extended table,
  so `w` is the chance of the actual machine's own game, not a free rational;
* the reward is that chance outside the top-miss test and `0` on it, which is the `v` of §2;
* the trial is the installed draw of §1 followed by `InstallGame.after`, with the test
  returning `(false, 0)`.

Five of the eight open hypotheses of `transfer_of_premises` are discharged here:

* `eager` from `InstallGame.eager`, which is the step that carried the whole link to the
  machine;
* `wle` and `vnn` from `chance_ok`;
* `kept` from the definition of the reward;
* `paid` from `uniformMean` and `chance_ok`, through `trialStep_mean`.

What `transfer_of_machine` still takes, all of it stated as a premise by §1 itself:

* `ok`, that `D` covers `InstallGame.domain`, which §1 requires of the common domain;
* `σ` and `sites`, the 128-bit seed chosen per key with its cover, which §1 also chooses;
* `covers`, `x` and `onMiss`, the top-miss premises of `Plan.lost_bound`.

So the only freedom left is the one §1 leaves: which seed and which HT3 draws. Nothing in
§3 to §5 is in Lean, and nothing here bounds the observed mean.

This module imports `Uniform2754FinalGame21`, whose closure reaches excluded tables, so it
does not build outside the project lead's tree and the smoke check skips it.
-/

namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of_not probEvent_eq_ev_ind)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External (chance_ok)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (after wins withKey domain)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

/-- `umean` is `Finset.expect` over the whole type. A private copy of the same helper in
`Uniform2752MachineTransfer`; the two can be shared once that module lands. -/
private theorem umean_expect {A : Type} [Fintype A] (f : A → ℚ) :
    umean A f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card]
  rfl

/-! ### The actual win chance, reward and trial -/

/-- The `w` of §2: the win chance of the actual game at the table `extend D ∅ g`. -/
def winChance {sz : Sizes} (pg : Programs sz) (player : Adversary sz) (Q : ℕ)
    (D : Finset Query) (sk : SecretKey) (g : ↥D → BitVec 256) : ℚ :=
  withKey pg player Q sk (extend D ∅ g)

/-- The `v` of §2: the win chance off the top-miss test, zero on it. -/
def reward {A : Type} {sz : Sizes} (pg : Programs sz) (player : Adversary sz) (Q : ℕ)
    (D : Finset Query) (d : Plan A) (sk : SecretKey) (g : ↥D → BitVec 256) : ℚ :=
  if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then 0
    else winChance pg player Q D sk g

/-- The last step of the trial of §1 at one raw packet table: draw the refresh, install, and
run the game from the key on, unless the resulting table fails the test. -/
def trialStep {A : Type} {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (d : Plan A) (σ : BitVec 128) (D : Finset Query) (cover : ∀ a, request σ a ∈ D)
    (sk : SecretKey) (r : RawTable) : ProbComp (Bool × ℕ) :=
  uniform (↥D → BitVec 256) >>= fun z =>
    if evalWithAnswerFn (extend D ∅ (install σ D cover r z)) (d.tree sk) = none
      then pure (false, 0)
      else runFixed (extend D ∅ (install σ D cover r z)) (after pg player sk) 0

theorem reward_nonneg {A : Type} {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (Q : ℕ) (D : Finset Query) (d : Plan A) (sk : SecretKey) (g : ↥D → BitVec 256) :
    0 ≤ reward pg player Q D d sk g := by
  unfold reward
  split
  · exact le_rfl
  · exact (chance_ok _ _).1

/-- The `paid` premise of §2 at the actual trial: the win probability of the last step is the
mean of the reward over the refresh. -/
theorem trialStep_mean {A : Type} {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (Q : ℕ) (d : Plan A) (σ : BitVec 128) (D : Finset Query) (cover : ∀ a, request σ a ∈ D)
    (sk : SecretKey) (r : RawTable) :
    Pr[wins Q | trialStep pg player d σ D cover sk r] =
      ENNReal.ofReal ((rawMean σ D cover (reward pg player Q D d sk) r : ℚ) : ℝ) := by
  have step (z : ↥D → BitVec 256) :
      expectedValue
          (if evalWithAnswerFn (extend D ∅ (install σ D cover r z)) (d.tree sk) = none
            then (pure (false, 0) : ProbComp (Bool × ℕ))
            else runFixed (extend D ∅ (install σ D cover r z)) (after pg player sk) 0)
          (fun y => ind (wins Q y)) =
        ENNReal.ofReal ((reward pg player Q D d sk (install σ D cover r z) : ℚ) : ℝ) := by
    unfold reward winChance
    by_cases hz : evalWithAnswerFn (extend D ∅ (install σ D cover r z)) (d.tree sk) = none
    · rw [if_pos hz, if_pos hz, expectedValue_pure, Rat.cast_zero, ENNReal.ofReal_zero,
        ind_of_not (show ¬ wins Q ((false, 0) : Bool × ℕ) from fun h => by
          exact Bool.false_ne_true h.1)]
    · rw [if_neg hz, if_neg hz, withKey]
      exact ((chance_ok _ _).2.2).symm
  rw [probEvent_eq_ev_ind, trialStep, expectedValue_bind]
  simp only [step]
  rw [uniformMean (fun z => reward pg player Q D d sk (install σ D cover r z))
      (fun z => reward_nonneg pg player Q D d sk _), umean_expect]
  rfl

/-! ### Inequality (1) at the actual machine -/

/-- Inequality (1) of the note for a 2,752-byte submission, with the win chance, the reward
and the trial instantiated with the actual ones. The remaining premises, `ok`, the seed `σ`
with `sites`, and `covers`, `x` and `onMiss`, are the ones §1 itself states.

The 2,752-byte shape enters through `d`, `x` and `onMiss`, which are what carry the HT3 heap
bound `717/2^142` of `Uniform2752.Top.empty_bound`. -/
theorem transfer_of_machine {A : Type} (d : Plan A) (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (D : Finset Query)
    (ok : domain (machinePrograms s) adv ⊆ D)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (covers : ∀ sk, footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : SecretKey → ∀ j : Top.Site, Top.Draw (↥D → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → Top.EmptyRoot (x sk) g) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      717 / 2 ^ 142 + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[wins Q | installedDraw
            (trialStep (machinePrograms s) adv d (σ sk) D (sites sk) sk)]) := by
  refine transfer_of_premises D d s adv Q
    (winChance (machinePrograms s) adv Q D)
    (reward (machinePrograms s) adv Q D d)
    σ sites
    (fun sk => trialStep (machinePrograms s) adv d (σ sk) D (sites sk) sk)
    (fun _ => wins Q)
    (Short2755.Primary.RootGame.Alias29.External.InstallGame.eager
      (machinePrograms s) adv Q D ok)
    covers x onMiss
    (fun _ _ => (chance_ok _ _).2.1)
    (fun sk g => reward_nonneg (machinePrograms s) adv Q D d sk g)
    ?_
    (fun sk r => trialStep_mean (machinePrograms s) adv Q d (σ sk) D (sites sk) sk r)
  intro sk g hg
  unfold reward
  rw [if_neg hg]

/-- The same conclusion in the shape of the reduction's `top` hypothesis. -/
theorem top_of_machine {A : Type} (d : Plan A) (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (D : Finset Query)
    (ok : domain (machinePrograms s) adv ⊆ D)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (covers : ∀ sk, footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : SecretKey → ∀ j : Top.Site, Top.Draw (↥D → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → Top.EmptyRoot (x sk) g) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      ENNReal.ofReal ((1 / 2 ^ 132 : ℚ) : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[wins Q | installedDraw
            (trialStep (machinePrograms s) adv d (σ sk) D (sites sk) sk)]) :=
  (transfer_of_machine d s adv Q D ok σ sites covers x onMiss).trans
    (add_le_add_left fixedLoss_le _)

end
end Uniform2752.Machine
