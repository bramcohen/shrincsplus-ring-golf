import LegacyImages2752
import Uniform2752GiveUpJointLive
import Uniform2752MarkPartition

/-!
# 17e restated: conditioning on the mark value

(Since 29 Dec stated on `legacy2752`, the submission with the earlier `Signer.image`: its
inputs come from `Uniform2752ImageLiveInstance`, which is about that image.)

The signer's mark is a function of the hash: it is computed from the HT3 key tree
(`SignSelectedSetup.Chosen.selected`), while `job`, `LiveImage` and `Inputs` take a fixed mark. So
`ImageLiveInstance.Inputs.machine` at a fixed mark is not satisfiable for a general `lost`. This
module implements the referee's conditioning step (paper answer relayed by primary, 27 Dec):
condition on the mark value.

Setting. `K : OracleComp HashSpec Y` is the key-tree computation and `μOf : Y → Mark` the mark it
determines (for the image, `K` is the HT3 top and `μOf` is `TopTokens.mark` of the selected pair).
For `μ : Mark`, `lostMu lost K μOf μ := do l ← lost; y ← K; pure (l || decide (μOf y ≠ μ))`.

Statements.
* `pr_le_pointwise`: a pointwise implication on every fixed hash transports probabilities between
  any two hash programs (the proof of `withKeyEvent_le`, for arbitrary programs).
* `tsum_partition`: `∑' μ, Pr[E ∧ g = μ | d] = Pr[E | d]` for any distribution `d`.
* `joint_le_tsum` (step 1, the partition): `Pr[good ∧ no output | lost] ≤
  ∑' μ, Pr[good ∧ no output | lostMu μ]`; every hash lies in the piece of its own mark.
* `tsum_good_le_one` (step 4): `∑' μ, Pr[lostMu μ = false] ≤ 1`.
* `weighted_of_live`: `gives_up_joint_avg_weighted` from a `LiveImage` (the weighted form, which
  keeps the factor `Pr[lost = false]`; the unweighted form would multiply the bound by `|Mark|`
  when summed).
* `gives_up_2752_marks` (steps 2 and 3): from, for every `μ`, the item-17e `Inputs` at
  `lost := lostMu μ`, `mark := μ` and `fresh` at those, the 2,752 bound
  `Pr[good ∧ no output] ≤ 1/2^395` for the original `lost`.

Named inputs, per `μ`: `inputs μ : Inputs sk m (lostMu μ) μ visit` (prices, machine, window,
key_sep, now asked only where the real mark is `μ`), and `fresh μ` (`FreshVisitAvg` at
`signDomain legacy2752 sk m (lostMu μ) μ visit`). The referee's added obligations are inside these:
(a) key_sep for `lostMu` (the key tree's footprint misses the message-salt range) is
`(inputs μ).key_sep`; (b) the visit feet must miss the key tree's footprint, which now lies in the
base, is a hypothesis of every route to `fresh μ` (`FootMissesBase`, `FreshScan.ScanMissesBase`).
The relayed list was cut after (b); later items are not recorded here.
Jointly satisfiable: as `Inputs` (`Uniform2752ImageLiveInstance`) and `fresh` (`Uniform2752FreshScan`),
taken per `μ`; at `lost := pure true` every `lostMu μ` is `pure true`-valued and all hold.
The domain `signDomain` changes with `μ`; no rewrite is needed because each piece is stated through
`withRandomOracle`, which does not mention a domain.
-/

namespace Uniform2752.GiveUp
namespace Marks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Uniform2752.GiveUp.ImageLive (LiveImage runReach_of_live key_of_live family_of_live
  joint_cover_of_live)
open Uniform2752.GiveUp.ImageLiveInstance (Inputs image2752 loaded_2752)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {Y : Type}
variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The weighted give-up bound from a `LiveImage`. -/
theorem weighted_of_live
    (I : LiveImage sub sk m lost mark visit (2^25) 26)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (runReach_of_live I (signDomain sub sk m lost mark visit)).base
      (runReach_of_live I (signDomain sub sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
  JointAvg.gives_up_joint_avg_weighted
    (runReach_of_live I (signDomain sub sk m lost mark visit))
    { sep := (key_of_live I (signDomain sub sk m lost mark visit)).1
      inBase := (key_of_live I (signDomain sub sk m lost mark visit)).2
      family := fun _ hl => family_of_live I hl }
    loaded fresh (joint_cover_of_live I)

set_option maxHeartbeats 1600000 in
/-- The 2,752 give-up bound, conditioned on the mark value (steps 2 and 3). -/
theorem gives_up_2752_marks (K : OracleComp HashSpec Y) (μOf : Y → Digest.Mark)
    (inputs : ∀ μ : Digest.Mark, Inputs sk m (lostMu lost K μOf μ) μ visit)
    (fresh : ∀ μ : Digest.Mark, Uniform2752.GiveUp.Avg2.FreshVisitAvg
      (D := signDomain legacy2752 sk m (lostMu lost K μOf μ) μ visit)
      (initialState legacy2752 .sign (sk,m)) μ visit (lostMu lost K μOf μ)
      (runReach_of_live (image2752 (inputs μ))
        (signDomain legacy2752 sk m (lostMu lost K μOf μ) μ visit)).base
      (runReach_of_live (image2752 (inputs μ))
        (signDomain legacy2752 sk m (lostMu lost K μOf μ) μ visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (legacy2752.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 := by
  have hc : ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
      (1 : ENNReal) / 2^395 := by
    have h : (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤
        ((1/2^395 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (Uniform2752.RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]
  calc _ ≤ ∑' μ : Digest.Mark, Pr[fun z => z.1 = false ∧ z.2.output = none |
          withRandomOracle (withKeyEvent (lostMu lost K μOf μ) (legacy2752.run .sign (sk,m)))] :=
        joint_le_tsum lost K μOf (legacy2752.run .sign (sk,m)) (fun r => r.output = none)
    _ ≤ ∑' μ : Digest.Mark, Pr[fun b => b = false |
          withRandomOracle (lostMu lost K μOf μ)] *
          ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
        ENNReal.tsum_le_tsum fun μ =>
          weighted_of_live (image2752 (inputs μ)) (loaded_2752 sk m) (fresh μ)
    _ = (∑' μ : Digest.Mark, Pr[fun b => b = false |
          withRandomOracle (lostMu lost K μOf μ)]) *
          ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
        ENNReal.tsum_mul_right
    _ ≤ 1 * ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
        by gcongr; exact tsum_good_le_one lost K μOf
    _ ≤ _ := by rw [one_mul]; exact hc

#print axioms weighted_of_live
#print axioms gives_up_2752_marks
end
end Marks
end Uniform2752.GiveUp
