import Uniform2752TopKey
import Uniform2754FinalLayouts21
import Uniform2754FinalRedraw21

/-! # The §2 algebra of the 2,752-byte machine transfer

**This module does not prove inequality (1) of
`docs/reduction/Uniform2754WorkerThreeMachine.md`.** It proves the algebra of §2 that stands
between the note's premises and (1), namely that

    δ + β * (observed term)

absorbs a per-key win chance, with `β = biasFactor` and the fixed loss `δ = 717/2^142` paid
once for a top-tree miss. In `transfer_of_premises` the win chance `w`, the reward `v`, the
seed `σ`, the continuation `next` and the event `win` are free variables, tied to the actual
machine only by the hypotheses `eager` and `paid`. Instantiating them with
`InstallGame.withKey`, the actual seed and the actual installed trial, which is what would
turn this into (1), needs `Uniform2754FinalGame21`, whose closure reaches excluded tables.

Four steps are proved here from the generic lemmas, not assumed.

* The fixed loss. `lostTableMean` turns `Plan.lost_bound` into the table average of the
  indicator of the deletion test, which is the form the key average of §2 consumes. The
  `717/2^142` is the HT3 heap bound of `Uniform2752.Top.empty_bound`, so the 2,752-byte
  shape of the submission enters only through `d`, `x` and `onMiss`.
* The change of measure. `transferAtKey` builds the note's `run` and `pay` out of a
  nonnegative reward and hands them to `installedTransfer`.
* The ideal mean. `idealEqTrial` identifies equation (2) of the note with the win
  probability of the installed draw, using `redraw_mean` and `layouts_card`.
* The allowance. `fixedLoss_le` is `717 ≤ 2^10`, so the loss fits one allowance of `2^-132`.

These eight are named open hypotheses of `transfer_of_premises` and `top_of_premises`, and
none of them is proved here:

* `eager`, the identity of the actual probability with the key average of the table mean of
  the per-key win chance. This is the note's `machine_experiment` and `InstallGame.eager`
  step, and it carries the whole link from `w` to the machine.
* `covers`, the top-miss cover on `D`.
* `x`, the HT3 draws, and `onMiss`, that a missing tree result implies `EmptyRoot`.
* `wle`, that `w` is a chance, and `vnn`, that the reward is nonnegative.
* `kept`, that the reward dominates the win chance off the test. Nothing is assumed on the
  test itself, where the reward is free to be `0`.
* `paid`, the conditional win probability of the last step of the trial at an installed
  table. This is the note's use of `redraw_mean`, `swapDraw` and `renew_mean`, and it is
  what ties the observed term to the mean of `v`.

Nothing here asserts `Retained.valid`, a bound on the observed mean, or any of the physical
matching of §3 and §4.
-/

namespace Uniform2752.Machine
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images Alias29.U2752.Keygen
open ShrincsGolfCandidate.CodeW (umean)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Counter92 (redraw redraw_mean)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option autoImplicit false

/-! ### Rational means cast to the reals -/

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

/-- A sum over a fibre is its size times its mean. -/
private theorem conditionalTotal {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (v : A → ℚ) (b : B) :
    (∑ r with f r = b, v r) =
      ((univ.filter fun r => f r = b).card : ℚ) * (𝔼 r ∈ univ.filter (fun r => f r = b), v r) := by
  let S := univ.filter fun r => f r = b
  change (∑ r ∈ S, v r) = (S.card : ℚ) * (𝔼 r ∈ S, v r)
  rw [expect_eq_sum_div_card]
  by_cases h : S = ∅
  · simp [h]
  · exact (mul_div_cancel₀ _ (by
      exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne' : (S.card : ℚ) ≠ 0)).symm

/-! ### The note's `run` and `pay` -/

variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a, request seed a ∈ D)

/-- `run r` of §2: the reward averaged over the refresh at one raw packet table. -/
def rawMean (v : (↥D → BitVec 256) → ℚ) (r : RawTable) : ℚ :=
  𝔼 z, v (install seed D cover r z)

/-- `pay u` of §2: the fibre average of `rawMean` over the raw tables of layout `u`. -/
def layoutPay (v : (↥D → BitVec 256) → ℚ) (u : Packet → List ℕ) : ℚ :=
  𝔼 r ∈ univ.filter (fun r : RawTable => unpackCoefficients r = u), rawMean seed D cover v r

theorem rawMean_nonneg (v : (↥D → BitVec 256) → ℚ) (nn : ∀ h, 0 ≤ v h) (r : RawTable) :
    0 ≤ rawMean seed D cover v r :=
  expect_nonneg fun _ _ => nn _

theorem layoutPay_nonneg (v : (↥D → BitVec 256) → ℚ) (nn : ∀ h, 0 ≤ v h)
    (u : Packet → List ℕ) : 0 ≤ layoutPay seed D cover v u :=
  expect_nonneg fun r _ => rawMean_nonneg seed D cover v nn r

/-- The change of measure of §2 at one secret key: the plain mean of a nonnegative reward
over the whole table is paid by `β` times the ideal mean (2) of the note. -/
theorem transferAtKey (v : (↥D → BitVec 256) → ℚ) (nn : ∀ h, 0 ≤ v h) (ideal : ℝ≥0∞)
    (matchesIdeal :
      ENNReal.ofReal ((∑ u ∈ layouts, layoutPay seed D cover v u : ℚ) / (fieldCount : ℝ)) ≤ ideal) :
    ENNReal.ofReal (𝔼 h, (v h : ℝ)) ≤ ENNReal.ofReal (biasFactor : ℝ) * ideal :=
  installedTransfer seed D cover (fun h => (v h : ℝ)) (rawMean seed D cover v)
    (layoutPay seed D cover v)
    (fun u _ => layoutPay_nonneg seed D cover v nn u)
    (fun r => (castMean fun z => v (install seed D cover r z)).le)
    (fun u _ => (conditionalTotal unpackCoefficients (rawMean seed D cover v) u).le)
    ideal matchesIdeal

/-! ### The installed draw and its mean -/

theorem layouts_nonempty : ((univ : Finset RawTable).image unpackCoefficients).Nonempty := by
  have h : layouts.Nonempty := card_pos.mp (by rw [layouts_card]; exact fieldCount_pos)
  exact h

/-- The packet stage of the trial of §1: a uniform layout, then a uniform raw packet table
in its fibre, then the continuation at that table. It takes no seed and no domain, because
the two draws are over `RawTable` alone; the seed and the domain enter through `install`
inside `next`. -/
def installedDraw {Ω : Type} (next : RawTable → ProbComp Ω) : ProbComp Ω :=
  redraw unpackCoefficients layouts_nonempty next

/-- Equation (2) of the note: the ideal mean of the installation is the win probability of
the installed draw, given the per-raw-table win probability. -/
theorem idealEqTrial (v : (↥D → BitVec 256) → ℚ) (nn : ∀ h, 0 ≤ v h)
    {Ω : Type} (next : RawTable → ProbComp Ω) (win : Ω → Prop)
    (paid : ∀ r, Pr[win | next r] = ENNReal.ofReal ((rawMean seed D cover v r : ℚ) : ℝ)) :
    Pr[win | installedDraw next] =
      ENNReal.ofReal ((∑ u ∈ layouts, layoutPay seed D cover v u : ℚ) / (fieldCount : ℝ)) := by
  rw [← expectedValue_ite_one]
  unfold installedDraw
  rw [redraw_mean unpackCoefficients layouts_nonempty next (fun z => if win z then 1 else 0)
      (rawMean seed D cover v) (rawMean_nonneg seed D cover v nn)
      (fun r => by rw [expectedValue_ite_one]; exact paid r)]
  congr 1
  have hl : (univ : Finset RawTable).image unpackCoefficients = layouts := rfl
  rw [hl]
  unfold layoutPay
  rw [expect_eq_sum_div_card, layouts_card, Rat.cast_div, Rat.cast_natCast]

/-! ### The fixed loss -/

/-- `Plan.lost_bound` in the form the key average consumes: the table average of the
indicator of a top-tree miss is at most `717/2^142`. -/
theorem lostTableMean {A : Type} (d : Plan A) (sk : SecretKey)
    (covers : footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : ∀ j : Top.Site, Top.Draw (↥D → BitVec 256) j)
    (onMiss : ∀ g, evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → Top.EmptyRoot x g) :
    ENNReal.ofReal
        (𝔼 g, if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then (1 : ℝ) else 0)
      ≤ 717 / 2 ^ 142 := by
  have key : Pr[fun l => l = true | withRandomOracle (d.lost sk)] =
      Pr[fun g => evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none | tableDraw D] := by
    rw [← probEvent_evalSPMF (withRandomOracle (d.lost sk)),
      withRandomOracle_eager _ D covers, probEvent_evalSPMF, probEvent_map]
    refine probEvent_congr' (fun g _ => ?_) rfl
    simp only [Function.comp_apply, Plan.lost, evalWithAnswerFn_map, Option.isNone_iff_eq_none]
  rw [← table_probability D (fun g => evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none), ← key]
  exact Plan.lost_bound d sk D covers x onMiss

/-- Since `717 ≤ 1024 = 2^10`, the fixed loss fits the single allowance of `2^-132` that
`top` spends. -/
theorem fixedLoss_le : (717 : ℝ≥0∞) / 2 ^ 142 ≤ ENNReal.ofReal ((1 / 2 ^ 132 : ℚ) : ℝ) := by
  have e : ENNReal.ofReal ((717 : ℝ) / 2 ^ 142) = (717 : ℝ≥0∞) / 2 ^ 142 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [← e]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  norm_num

/-! ### The transfer -/

/-- The §2 algebra behind inequality (1), **not (1) itself**. `w sk` is a per-key,
per-table win chance and `v sk` a reward; both are free variables, as are `σ`, `next` and
`win`. The link to the actual machine is carried entirely by the open hypotheses `eager`
and `paid`, and `σ` is an arbitrary seed rather than the seed of the actual coefficient
reads. To obtain (1), instantiate `w` with `InstallGame.withKey`, `σ` with the actual seed,
and `next` and `win` with the actual installed trial, and discharge `eager` from
`machine_experiment` and `InstallGame.eager`. The open hypotheses are `eager`, `covers`,
`x`, `onMiss`, `wle`, `vnn`, `kept` and `paid`. -/
theorem transfer_of_premises {A : Type} (d : Plan A) (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (w v : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (next : SecretKey → RawTable → ProbComp Ω) (win : SecretKey → Ω → Prop)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (covers : ∀ sk, footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : SecretKey → ∀ j : Top.Site, Top.Draw (↥D → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → Top.EmptyRoot (x sk) g)
    (wle : ∀ sk g, w sk g ≤ 1)
    (vnn : ∀ sk g, 0 ≤ v sk g)
    (kept : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) ≠ none → w sk g ≤ v sk g)
    (paid : ∀ sk r, Pr[win sk | next sk r] =
      ENNReal.ofReal ((rawMean (σ sk) D (sites sk) (v sk) r : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      717 / 2 ^ 142 + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win sk | installedDraw (next sk)]) := by
  have key (sk : SecretKey) :
      ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        717 / 2 ^ 142 + ENNReal.ofReal (biasFactor : ℝ) *
          Pr[win sk | installedDraw (next sk)] := by
    have hind := lostTableMean D d sk (covers sk) (x sk) (onMiss sk)
    have htrial := idealEqTrial (σ sk) D (sites sk) (v sk) (vnn sk) (next sk) (win sk) (paid sk)
    have hbeta : ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) ≤
        ENNReal.ofReal (biasFactor : ℝ) *
          Pr[win sk | installedDraw (next sk)] := by
      rw [htrial]
      exact transferAtKey (σ sk) D (sites sk) (v sk) (vnn sk) _ le_rfl
    have hi : (0 : ℝ) ≤
        𝔼 g, if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then (1 : ℝ) else 0 :=
      expect_nonneg fun g _ => by split <;> norm_num
    have hv : (0 : ℝ) ≤ 𝔼 g, ((v sk g : ℚ) : ℝ) :=
      expect_nonneg fun g _ => Rat.cast_nonneg.mpr (vnn sk g)
    have hsplit : ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ) ≤
        (𝔼 g, if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then (1 : ℝ) else 0) +
          𝔼 g, ((v sk g : ℚ) : ℝ) := by
      rw [umean_real, ← expect_add_distrib]
      refine expect_le_expect fun g _ => ?_
      by_cases hg : evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none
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
            ((𝔼 g, if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then (1 : ℝ) else 0) +
              𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_le_ofReal hsplit
      _ = ENNReal.ofReal
            (𝔼 g, if evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none then (1 : ℝ) else 0) +
          ENNReal.ofReal (𝔼 g, ((v sk g : ℚ) : ℝ)) := ENNReal.ofReal_add hi hv
      _ ≤ _ := add_le_add hind hbeta
  rw [← machine_experiment s adv, eager]
  refine le_trans (expectedValue_mono ($ᵗ SecretKey : ProbComp SecretKey)
    (g := fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ))
    (h := fun sk => 717 / 2 ^ 142 + ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)]) key) (le_of_eq ?_)
  have hc : ∀ sk : SecretKey, ENNReal.ofReal (biasFactor : ℝ) *
      Pr[win sk | installedDraw (next sk)] =
      Pr[win sk | installedDraw (next sk)] *
        ENNReal.ofReal (biasFactor : ℝ) := fun _ => mul_comm _ _
  rw [expectedValue_add, expectedValue_const (by simp)]
  congr 1
  simp only [hc]
  rw [expectedValue_mul_const, mul_comm]

/-- The same conclusion in the shape of the `top` hypothesis of the reduction: one allowance
of `2^-132` plus `β` times the observed term. It carries the same eight open hypotheses as
`transfer_of_premises`, so it is not yet a proof that the actual machine meets `top`. -/
theorem top_of_premises {A : Type} (d : Plan A) (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (w v : SecretKey → (↥D → BitVec 256) → ℚ)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    {Ω : Type} (next : SecretKey → RawTable → ProbComp Ω) (win : SecretKey → Ω → Prop)
    (eager : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (machinePrograms s) adv] =
      expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun sk => ENNReal.ofReal ((umean (↥D → BitVec 256) (w sk) : ℚ) : ℝ)))
    (covers : ∀ sk, footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : SecretKey → ∀ j : Top.Site, Top.Draw (↥D → BitVec 256) j)
    (onMiss : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → Top.EmptyRoot (x sk) g)
    (wle : ∀ sk g, w sk g ≤ 1)
    (vnn : ∀ sk g, 0 ≤ v sk g)
    (kept : ∀ sk g,
      evalWithAnswerFn (extend D ∅ g) (d.tree sk) ≠ none → w sk g ≤ v sk g)
    (paid : ∀ sk r, Pr[win sk | next sk r] =
      ENNReal.ofReal ((rawMean (σ sk) D (sites sk) (v sk) r : ℚ) : ℝ)) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | s.securityExperiment adv] ≤
      ENNReal.ofReal ((1 / 2 ^ 132 : ℚ) : ℝ) + ENNReal.ofReal (biasFactor : ℝ) *
        expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => Pr[win sk | installedDraw (next sk)]) :=
  (transfer_of_premises D d s adv Q w v σ sites next win eager covers x onMiss wle vnn kept
    paid).trans (add_le_add_left fixedLoss_le _)

end
end Uniform2752.Machine
