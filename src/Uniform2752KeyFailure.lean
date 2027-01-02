import Uniform2752JointSeamAvg
import Uniform2752TopKey

/-!
# The shared key event, counted once (item 17d, setup note §6)

Transcribes the assembly of §6 of `docs/reduction/Uniform2754WorkerThreeRetrySetup.md`. The key
event `Plan.lost` costs at most `717/2^142` (`Plan.lost_bound`), and it is charged once in
`AverageEvidence` on either route of `FailureEvidence`.

* `key_direct`: `717/2^142 ≤ 2047/2^139`, the key allowance of the direct route
  (`failures_of_family`). The total is then `725/2^142`, within `FAILURE = 16384/2^142`.
* `key_split`: `717/2^142 ≤ 28/2^133`, the `small` field of `FailureEvidence.split`.
* `evidence_direct`: a keygen plan `d`, a model, the `Plan.lost_bound` inputs at every key and a
  `JointSeamAvg.Family` for `d.lost` give `AverageEvidence` with `lost = d.lost` and
  `eK = 717/2^142`.
* `evidence_split`: the same on the split route, with the `covers` and `early` fields of
  `FailureEvidence.split` as hypotheses in place of the `Family`.

The draws, the empty-root implication, the `Family` and the split fields are genuine inputs, as
the note says. Hypotheses, satisfiable together: they are the hypotheses of theorems on main
(`Plan.lost_bound`, `failures_of_family`, `FailureEvidence.split`), with no new condition added.
-/
set_option autoImplicit false

namespace Alias29.U2752
open ShrincsGolf OracleComp OracleComp.EvalDist Alias29.Contest
open Uniform2752.Top
noncomputable section

theorem key_direct : (717 : ENNReal) / 2^142 ≤ 2047 / 2^139 := by
  have real : (717 : ℝ) / 2^142 ≤ 2047 / 2^139 := by norm_num
  have h := ENNReal.ofReal_le_ofReal real
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [ENNReal.ofReal_pow] using h

theorem key_split : (717 : ENNReal) / 2^142 ≤ 28 / 2^133 := by
  have real : (717 : ℝ) / 2^142 ≤ 28 / 2^133 := by norm_num
  have h := ENNReal.ofReal_le_ofReal real
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [ENNReal.ofReal_pow] using h

variable {A : Type} (d : Keygen.Plan A) (s : Submission)
  (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk,m)))
  (D : SecretKey → Finset Query)
  (covers : ∀ sk, footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D sk)
  (x : ∀ sk, ∀ j : Site, Draw (D sk → BitVec 256) j)
  (onMiss : ∀ sk g, evalWithAnswerFn (extend (D sk) ∅ g) (d.tree sk) = none → EmptyRoot (x sk) g)

/-- §6, direct route: the key event at `717/2^142`, charged once. -/
def evidence_direct {Out : Type} (F : Uniform2752.GiveUp.JointSeamAvg.Family s d.lost Out) :
    AverageEvidence s where
  model := model
  lost := d.lost
  eK := 717 / 2^142
  key := fun sk => d.lost_bound sk (D sk) (covers sk) (x sk) (onMiss sk)
  failures := Uniform2752.GiveUp.JointSeamAvg.failures_of_family F key_direct

/-- §6, split route: the key event at `717/2^142 ≤ 28/2^133`, charged once. -/
def evidence_split
    (cov : ∀ sk m, footprint (liftM (CostBound.joint (d.lost sk) (s.run .sign (sk,m))) :
      OracleComp World _) ⊆ (model sk).queries)
    (early : ∀ sk, (model sk).earlyMass (d.lost sk) ≤ 1 / (2 : ℝ)^389) :
    AverageEvidence s where
  model := model
  lost := d.lost
  eK := 717 / 2^142
  key := fun sk => d.lost_bound sk (D sk) (covers sk) (x sk) (onMiss sk)
  failures := FailureEvidence.split key_split cov early

theorem evidence_direct_eK {Out : Type} (F : Uniform2752.GiveUp.JointSeamAvg.Family s d.lost Out) :
    (evidence_direct d s model D covers x onMiss F).eK = 717 / 2^142 := rfl

end
end Alias29.U2752
