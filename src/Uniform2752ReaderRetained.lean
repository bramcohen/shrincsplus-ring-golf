import Uniform2752MachineTransferGame
import HonestOracleEagerComplement

/-! Delete the failure of the shared all-message test before changing
the table law. The installed trial uses the same test after installation. -/
namespace Uniform2752.Machine.Retained
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of_not probEvent_eq_ev_ind)
open Short2755.Windows (biasFactor floorQ)
open Short2755.Primary.RootGame.Alias29.External (chance_ok)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (after wins withKey domain)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

open Short2755.Primary.RootGame.Alias29.External.InstallGame
set_option exponentiation.threshold 10000

/-- A finite mean of rationals cast to `ℝ` is the real mean of the casts. -/
private theorem castMean {A : Type} [Fintype A] (f : A → ℚ) :
    (𝔼 r, (f r : ℝ)) = ((𝔼 r, f r : ℚ) : ℝ) := by
  simp only [Fintype.expect_eq_sum_div_card, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]

/-- `umean` is the mean of `Finset.expect` over the whole type. -/
private theorem umean_eq_expect {A : Type} [Fintype A] (f : A → ℚ) :
    umean A f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card]
  rfl

/-- The real form of `umean` used by the key average. -/
private theorem umean_real {A : Type} [Fintype A] (f : A → ℚ) :
    ((umean A f : ℚ) : ℝ) = 𝔼 a, (f a : ℝ) := by
  rw [castMean, umean_eq_expect]

/-- The `v` of §2: the win chance off the deleted tables, zero on it. -/
def reward {sz : Sizes} (pg : Programs sz) (player : Adversary sz) (Q : ℕ)
    (D : Finset Query) (bad : SecretKey → (↥D → BitVec 256) → Prop) (sk : SecretKey) (g : ↥D → BitVec 256) : ℚ :=
  if bad sk g then 0
    else winChance pg player Q D sk g

/-- The last step of the trial of §1 at one raw packet table: draw the refresh, install, and
run the game from the key on, unless the resulting table fails the test. -/
def trialStep {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (σ : BitVec 128) (D : Finset Query) (bad : SecretKey → (↥D → BitVec 256) → Prop) (cover : ∀ a, request σ a ∈ D)
    (sk : SecretKey) (r : RawTable) : ProbComp (Bool × ℕ) :=
  uniform (↥D → BitVec 256) >>= fun z =>
    if bad sk (install σ D cover r z)
      then pure (false, 0)
      else runFixed (extend D ∅ (install σ D cover r z)) (after pg player sk) 0

theorem reward_nonneg {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (Q : ℕ) (D : Finset Query) (bad : SecretKey → (↥D → BitVec 256) → Prop) (sk : SecretKey) (g : ↥D → BitVec 256) :
    0 ≤ reward pg player Q D bad sk g := by
  unfold reward
  split
  · exact le_rfl
  · exact (chance_ok _ _).1

/-- The `paid` premise of §2 at the actual trial: the win probability of the last step is the
mean of the reward over the refresh. -/
theorem trialStep_mean {sz : Sizes} (pg : Programs sz) (player : Adversary sz)
    (Q : ℕ) (σ : BitVec 128) (D : Finset Query) (bad : SecretKey → (↥D → BitVec 256) → Prop) (cover : ∀ a, request σ a ∈ D)
    (sk : SecretKey) (r : RawTable) :
    Pr[wins Q | trialStep pg player σ D bad cover sk r] =
      ENNReal.ofReal ((rawMean σ D cover (reward pg player Q D bad sk) r : ℚ) : ℝ) := by
  have step (z : ↥D → BitVec 256) :
      expectedValue
          (if bad sk (install σ D cover r z)
            then (pure (false, 0) : ProbComp (Bool × ℕ))
            else runFixed (extend D ∅ (install σ D cover r z)) (after pg player sk) 0)
          (fun y => ind (wins Q y)) =
        ENNReal.ofReal ((reward pg player Q D bad sk (install σ D cover r z) : ℚ) : ℝ) := by
    unfold reward winChance
    by_cases hz : bad sk (install σ D cover r z)
    · rw [if_pos hz, if_pos hz, expectedValue_pure, Rat.cast_zero, ENNReal.ofReal_zero,
        ind_of_not (show ¬ wins Q ((false, 0) : Bool × ℕ) from fun h => by
          exact Bool.false_ne_true h.1)]
    · rw [if_neg hz, if_neg hz, withKey]
      exact ((chance_ok _ _).2.2).symm
  rw [probEvent_eq_ev_ind, trialStep, expectedValue_bind]
  simp only [step]
  rw [uniformMean (fun z => reward pg player Q D bad sk (install σ D cover r z))
      (fun z => reward_nonneg pg player Q D bad sk _), umean_eq_expect]
  rfl


def failed (s : Submission) (D : Finset Query) (sk : SecretKey) (g : ↥D → BitVec 256) : Prop :=
  ¬ ∀ msg : Message, (evalWithAnswerFn (extend D ∅ g) (s.honest sk msg)).success = true

def installed (s : Submission) (adv : Adversary s.sizes) (Q : ℕ) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D) : ENNReal :=
  expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
    (fun sk => Pr[wins Q | installedDraw
      (trialStep (machinePrograms s) adv (σ sk) D (failed s D) (sites sk) sk)])

theorem retained_win (s : Submission) (adv : Adversary s.sizes) (Q : ℕ) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (ok : domain (machinePrograms s) adv ⊆ D)
    (complete : s.Completeness)
    (covers : ∀ sk, footprint (liftM (s.everyMessageSucceeds sk) : OracleComp World Bool) ⊆ D) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      ENNReal.ofReal (floorQ : ℝ) + ENNReal.ofReal (biasFactor : ℝ) * installed s adv Q D σ sites := by
  let pg := machinePrograms s
  let w := winChance pg adv Q D
  let v := reward pg adv Q D (failed s D)
  let next := fun sk => trialStep pg adv (σ sk) D (failed s D) (sites sk) sk
  let win := fun _ : SecretKey => wins Q
  have vnn := reward_nonneg pg adv Q D (failed s D)
  have paid := fun sk => trialStep_mean pg adv Q (σ sk) D (failed s D) (sites sk) sk
  have wle : ∀ sk g, w sk g ≤ 1 := fun _ _ => (chance_ok _ _).2.1
  have kept : ∀ sk g, ¬ failed s D sk g → w sk g ≤ v sk g := by
    intro sk g hg
    unfold v reward
    rw [if_neg hg]
  have hf : FAILURE = ENNReal.ofReal (floorQ : ℝ) := by
    unfold FAILURE floorQ
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have eagerEq := Short2755.Primary.RootGame.Alias29.External.InstallGame.eager pg adv Q D ok
  change _ ≤ ENNReal.ofReal (floorQ : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey) (fun sk => Pr[win sk | installedDraw (next sk)])
  have key (sk : SecretKey) :
      ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        ENNReal.ofReal (floorQ : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
          Pr[win sk | installedDraw (next sk)] := by
    have hind : ENNReal.ofReal (𝔼 g, if failed s D sk g then (1 : ℝ) else 0) ≤
        ENNReal.ofReal (floorQ : ℝ) := by
      rw [← table_probability D (failed s D sk), ← hf]
      exact s.not_all_le_failure complete sk D (covers sk)
    have htrial := idealEqTrial (σ sk) D (sites sk) (v sk) (vnn sk) (next sk) (win sk) (paid sk)
    have hbeta : ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) ≤
        ENNReal.ofReal (biasFactor : ℝ) *
          Pr[win sk | installedDraw (next sk)] := by
      rw [htrial]
      exact transferAtKey (σ sk) D (sites sk) (v sk) (vnn sk) _ le_rfl
    have hi : (0 : ℝ) ≤
        𝔼 g, if failed s D sk g then (1 : ℝ) else 0 :=
      expect_nonneg fun g _ => by split <;> norm_num
    have hv : (0 : ℝ) ≤ 𝔼 g, ((v sk g : ℚ) : ℝ) :=
      expect_nonneg fun g _ => Rat.cast_nonneg.mpr (vnn sk g)
    have hsplit : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        (𝔼 g, if failed s D sk g then (1 : ℝ) else 0) +
          𝔼 g, ((v sk g : ℚ) : ℝ) := by
      rw [umean_real, ← expect_add_distrib]
      refine expect_le_expect fun g _ => ?_
      by_cases hg : failed s D sk g
      · rw [if_pos hg]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ 1 := by exact_mod_cast wle sk g
        have h2 : (0 : ℝ) ≤ ((v sk g : ℚ) : ℝ) := Rat.cast_nonneg.mpr (vnn sk g)
        linarith
      · rw [if_neg hg]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ ((v sk g : ℚ) : ℝ) := by
          exact_mod_cast kept sk g hg
        linarith
    calc ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)
        ≤ ENNReal.ofReal
            ((𝔼 g, if failed s D sk g then (1 : ℝ) else 0) +
              𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_le_ofReal hsplit
      _ = ENNReal.ofReal
            (𝔼 g, if failed s D sk g then (1 : ℝ) else 0) +
          ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_add hi hv
      _ ≤ _ := add_le_add hind hbeta
  rw [← machine_experiment s adv]
  refine le_trans eagerEq.le ?_
  refine le_trans (expectedValue_mono ($ᵗ SecretKey : ProbComp SecretKey)
    (g := fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ))
    (h := fun sk => ENNReal.ofReal (floorQ : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)]) key) (le_of_eq ?_)
  have hc : ∀ sk : SecretKey, ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)] =
      Pr[win sk | installedDraw (next sk)] *
        ENNReal.ofReal (biasFactor : ℝ) := fun _ => mul_comm _ _
  rw [expectedValue_add, expectedValue_const (by simp)]
  congr 1
  simp only [hc]
  rw [expectedValue_mul_const, mul_comm]

end
end Uniform2752.Machine.Retained
