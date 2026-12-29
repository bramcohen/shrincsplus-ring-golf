import Uniform2754IssueLogContinuation

/-! Transfer the installed reader with a per-secret bound on the rejected
tables. The bound is taken before installation, as in ReaderTop2752 §1. -/
namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of_not probEvent_eq_ev_ind)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

private theorem umean_expect_test {A : Type} [Fintype A] (f : A → ℚ) :
    umean A f = 𝔼 a, f a := by
  rw [Fintype.expect_eq_sum_div_card]
  rfl

/-- Compare a nonnegative reward on kept tables with the unfiltered chance. -/
theorem transfer_of_test (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (Q : ℕ) (w v : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (next : SecretKey → RawTable → ProbComp Ω) (win : SecretKey → Ω → Prop)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (test : SecretKey → (↥D → BitVec 256) → Prop)
    (reject : ∀ sk, ENNReal.ofReal (𝔼 g, if ¬ test sk g then (1 : ℝ) else 0) ≤ FAILURE)
    (wle : ∀ sk g, w sk g ≤ 1)
    (vnn : ∀ sk g, 0 ≤ v sk g)
    (kept : ∀ sk g, test sk g → w sk g ≤ v sk g)
    (paid : ∀ sk r, Pr[win sk | next sk r] =
      ENNReal.ofReal ((rawMean (σ sk) D (sites sk) (v sk) r : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win sk | installedDraw (next sk)]) := by
  have key (sk : SecretKey) :
      ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        FAILURE + ENNReal.ofReal (biasFactor : ℝ) * Pr[win sk | installedDraw (next sk)] := by
    have hind := reject sk
    have htrial := idealEqTrial (σ sk) D (sites sk) (v sk) (vnn sk) (next sk) (win sk) (paid sk)
    have hbeta : ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) ≤
        ENNReal.ofReal (biasFactor : ℝ) * Pr[win sk | installedDraw (next sk)] := by
      rw [htrial]
      exact transferAtKey (σ sk) D (sites sk) (v sk) (vnn sk) _ le_rfl
    have hi : (0 : ℝ) ≤ 𝔼 g, if ¬ test sk g then (1 : ℝ) else 0 :=
      expect_nonneg fun g _ => by split <;> norm_num
    have hv : (0 : ℝ) ≤ 𝔼 g, ((v sk g : ℚ) : ℝ) :=
      expect_nonneg fun g _ => Rat.cast_nonneg.mpr (vnn sk g)
    have hsplit : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        (𝔼 g, if ¬ test sk g then (1 : ℝ) else 0) + 𝔼 g, ((v sk g : ℚ) : ℝ) := by
      have hu : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) = 𝔼 g, ((w sk g : ℚ) : ℝ) := by
        rw [umean_expect_test]
        simp only [Fintype.expect_eq_sum_div_card, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
      rw [hu, ← expect_add_distrib]
      refine expect_le_expect fun g _ => ?_
      by_cases hg : test sk g
      · rw [if_neg (not_not.mpr hg)]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ ((v sk g : ℚ) : ℝ) := by exact_mod_cast kept sk g hg
        simpa only [zero_add] using h1
      · rw [if_pos hg]
        have h1 : ((w sk g : ℚ) : ℝ) ≤ 1 := by exact_mod_cast wle sk g
        have h2 : (0 : ℝ) ≤ ((v sk g : ℚ) : ℝ) := Rat.cast_nonneg.mpr (vnn sk g)
        exact h1.trans (le_add_of_nonneg_right h2)
    calc ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)
        ≤ ENNReal.ofReal
            ((𝔼 g, if ¬ test sk g then (1 : ℝ) else 0) +
              𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_le_ofReal hsplit
      _ = ENNReal.ofReal (𝔼 g, if ¬ test sk g then (1 : ℝ) else 0) +
          ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_add hi hv
      _ ≤ _ := add_le_add hind hbeta
  rw [← machine_experiment s adv, eager]
  refine le_trans (expectedValue_mono ($ᵗ SecretKey : ProbComp SecretKey)
    (g := fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ))
    (h := fun sk => FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)]) key) (le_of_eq ?_)
  have hc : ∀ sk : SecretKey, ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)] =
      Pr[win sk | installedDraw (next sk)] * ENNReal.ofReal (biasFactor : ℝ) :=
    fun _ => mul_comm _ _
  rw [expectedValue_add, expectedValue_const (by simp [FAILURE])]
  congr 1
  simp only [hc]
  rw [expectedValue_mul_const, mul_comm]

/-- (2) with the X continuation: the reward is `1[test]·w` and the trial is `gatedStep`, so the
`kept` and `paid` premises are discharged. `cont sk h` is the run from the key on at the
installed table `h`, with win chance `w sk h`. -/
theorem transfer_of_test_gated (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (Q : ℕ) (w : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (lose : Ω) (win : Ω → Prop) (nl : ¬ win lose)
    (cont : SecretKey → (↥D → BitVec 256) → ProbComp Ω)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (test : SecretKey → (↥D → BitVec 256) → Prop)
    (reject : ∀ sk, ENNReal.ofReal (𝔼 g, if ¬ test sk g then (1 : ℝ) else 0) ≤ FAILURE)
    (wle : ∀ sk g, w sk g ≤ 1) (wnn : ∀ sk g, 0 ≤ w sk g)
    (cw : ∀ sk h, Pr[win | cont sk h] = ENNReal.ofReal ((w sk h : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win | installedDraw
            (gatedStep (σ sk) D (sites sk) lose (test sk) (cont sk))]) :=
  transfer_of_test s adv D Q w
    (fun sk => gated D (test sk) (w sk)) σ sites
    (fun sk => gatedStep (σ sk) D (sites sk) lose (test sk) (cont sk))
    (fun _ => win) eager test reject wle
    (fun sk => gated_nonneg D _ (w sk) (wnn sk))
    (fun sk g hg => by simp only [gated, if_pos hg]; exact le_rfl)
    (fun sk r => gated_mean (σ sk) D (sites sk) lose win nl _ (cont sk) (w sk) (wnn sk) (cw sk) r)

#print axioms transfer_of_test
#print axioms transfer_of_test_gated
end
end Uniform2752.Machine
