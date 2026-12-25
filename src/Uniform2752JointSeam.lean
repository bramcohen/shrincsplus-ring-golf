import Uniform2752GiveUpJoint
import HonestPointwise
import HonestSignCutoff
import Assembly2752

/-! Statement and proofs; built by the lead before landing.

The seam of `docs/reduction/HonestSide2752Dependencies.md` (the one arrow "matched by eye"), and the lift.

1. `joint_eq_withKeyEvent`: `CostBound.joint` (`HonestSignCutoff.lean:50`) is `withKeyEvent` (`HonestPointwise.lean:16`) at
   the `RunResult` type. Both are `do let l ← lost; let r ← sign; pure (l, r)`, so it is by unfolding (`rfl`).
2. `tail_fixed`: the `tail` field of `FailureEvidence.direct` (`Assembly2752.lean:62`) for ONE fixed `(sk, m)`, from the
   conclusion of `Uniform2752.GiveUp.gives_up_joint` (`Uniform2752GiveUpJoint.lean:45`), whose hypotheses `R G loaded inBase
   sep cover` and the data `mark visit` are collected in one structure `Inputs sub sk m lost Out`.
3. The lift: `Family sub lost Out` is the family of `Inputs` indexed by `(sk, m)` (the key event `lost sk` depends on `sk`
   only). `tail_all` is the `tail` field for all `sk m`; `failures_of_family` is `FailureEvidence.direct` at
   `eT = 1 / 2^395` when `eK ≤ 2047 / 2^139`, the budget being `frames_only_budget` (`HonestPointwise.lean:106`).

Hypotheses: none beyond the fields of `Inputs` (model: `mark`, `visit`, `reach`, `gate`; machine: `loaded`, `sep`, `cover`,
`inBase`; these are exactly the hypotheses of `gives_up_joint`) and `eK ≤ 2047 / 2^139`. Joint satisfiability: the fields of
`Inputs` are the hypotheses of `gives_up_joint`, which main states with no further assumption; they are satisfiable
whenever that theorem is not vacuous; no new hypothesis is added. -/

set_option autoImplicit false

namespace Uniform2752.GiveUp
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
  reach : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m)) visit
  gate : Gate (initialState sub .sign (sk,m)) mark visit lost reach.base reach.foot
  loaded : Loaded (initialState sub .sign (sk,m)) m
  inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    ∀ hq : q ∈ signDomain sub sk m lost mark visit,
      (⟨q, hq⟩ : signDomain sub sk m lost mark visit) ∈ reach.base
  sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (message (initialState sub .sign (sk,m)))
  cover : ∀ h, evalWithAnswerFn h lost = false →
    (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
    Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
      (2^25) 26 h = true

/-- The `tail` field of `FailureEvidence.direct` for one fixed `(sk, m)`. -/
theorem tail_fixed {sub : Submission} {sk : SecretKey} {m : Message}
    {lost : OracleComp HashSpec Bool} {Out : Type} (I : Inputs sub sk m lost Out) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  rw [joint_eq_withKeyEvent]
  exact gives_up_joint I.reach I.gate I.loaded I.inBase I.sep I.cover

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
    ((add_le_add_right hK _).trans_eq ShrincsGolf.Submission.frames_only_budget)

#print axioms joint_eq_withKeyEvent
#print axioms tail_fixed
#print axioms tail_all
#print axioms failures_of_family
end
end Uniform2752.GiveUp
