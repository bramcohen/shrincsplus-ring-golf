import Uniform2752GiveUpJointAvg
import HonestPointwise
import HonestSignCutoff
import Assembly2752

/-! Statement and proofs; built by the lead before landing.

The seam of `docs/reduction/HonestSide2752Dependencies.md` on the averaged route: the same lift as
`Uniform2752JointSeam` (kept as is, pointwise `Gate`), restated over `gives_up_joint_of_image`
(`Uniform2752GiveUpJointAvg.lean:66-160`), whose inputs are a `CandidateImage` and the average `FreshVisitAvg` at
`FreshRetry.ceiling` instead of the pointwise `Gate`.

1. `Inputs sub sk m lost Out`: `mark`, `visit`, `image : CandidateImage sub sk m lost mark visit (2^25) 26`, `loaded`,
   and `fresh : FreshVisitAvg` at `runReach_of_image image (signDomain ..)` and `FreshRetry.ceiling`; exactly the
   hypotheses of `gives_up_joint_of_image` (no `nolost`).
2. `tail_fixed`: the `tail` field of `FailureEvidence.direct` (`Assembly2752.lean:62`) for one `(sk, m)`, via
   `joint_eq_withKeyEvent` (`rfl`: `CostBound.joint` is `withKeyEvent` at the `RunResult` type).
3. `Family`, `tail_all`, `failures_of_family`: the lift over all `(sk, m)` and `FailureEvidence.direct` at
   `eT = 1 / 2^395` when `eK <= 2047 / 2^139` (`frames_only_budget`).

Hypotheses: the fields of `Inputs` only, plus `eK <= 2047 / 2^139`. `fresh` is not given by `CandidateImage` (header of
`Uniform2752GiveUpJointAvg`); it is the average over the digest and the redraw at strongly ready tables. Joint
satisfiability: these are the hypotheses of a theorem main states with nothing added; they hold whenever it is not
vacuous. -/

set_option autoImplicit false

namespace Uniform2752.GiveUp.JointSeamAvg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open scoped Classical BigOperators
noncomputable section
attribute [local irreducible] footprint stream seed message index

/-- The two conditioning constants of the seam are one definition. -/
theorem joint_eq_withKeyEvent {α : Type} (lost : OracleComp HashSpec Bool)
    (p : OracleComp HashSpec (RunResult α)) :
    Alias29.Contest.CostBound.joint lost p = Alias29.Contest.withKeyEvent lost p := rfl

/-- The inputs of `gives_up_joint` at one `(sk, m)`. -/
structure Inputs (sub : Submission) (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool) (Out : Type) where
  mark : Digest.Mark
  visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)
  image : Uniform2752.GiveUp.ImageAbstract.CandidateImage sub sk m lost mark visit (2^25) 26
  loaded : Loaded (initialState sub .sign (sk,m)) m
  fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := signDomain sub sk m lost mark visit)
    (initialState sub .sign (sk,m)) mark visit lost
    (Uniform2752.GiveUp.ImageAbstract.runReach_of_image image
      (signDomain sub sk m lost mark visit)).base
    (Uniform2752.GiveUp.ImageAbstract.runReach_of_image image
      (signDomain sub sk m lost mark visit)).foot
    Uniform2752.FreshRetry.ceiling

/-- The `tail` field of `FailureEvidence.direct` for one fixed `(sk, m)`. -/
theorem tail_fixed {sub : Submission} {sk : SecretKey} {m : Message}
    {lost : OracleComp HashSpec Bool} {Out : Type} (I : Inputs sub sk m lost Out) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  rw [joint_eq_withKeyEvent]
  exact Uniform2752.GiveUp.JointAvg.gives_up_joint_of_image I.image I.loaded I.fresh

/-- One structure of inputs for every `(sk, m)`; the key event may depend on `sk`. -/
structure Family (sub : Submission) (lost : SecretKey → OracleComp HashSpec Bool) (Out : Type) where
  at_ : ∀ (sk : SecretKey) (m : Message), Inputs sub sk m (lost sk) Out

/-- The `tail` field for all `sk m`. -/
theorem tail_all {sub : Submission} {lost : SecretKey → OracleComp HashSpec Bool} {Out : Type}
    (F : Family sub lost Out) :
    ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (lost sk) (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  fun sk m => tail_fixed (F.at_ sk m)

/-- `FailureEvidence.direct` at `eT = 1 / 2^395`, given the key bound `eK ≤ 2047 / 2^139`. -/
theorem failures_of_family {sub : Submission}
    {model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk,m))}
    {lost : SecretKey → OracleComp HashSpec Bool} {Out : Type} (F : Family sub lost Out)
    {eK : ENNReal} (hK : eK ≤ (2047 : ENNReal) / 2^139) :
    FailureEvidence sub model lost eK :=
  FailureEvidence.direct (1 / 2^395) (tail_all F)
    ((add_le_add hK le_rfl).trans_eq ShrincsGolf.Submission.frames_only_budget)

#print axioms joint_eq_withKeyEvent
#print axioms tail_fixed
#print axioms tail_all
#print axioms failures_of_family
end
end Uniform2752.GiveUp.JointSeamAvg
