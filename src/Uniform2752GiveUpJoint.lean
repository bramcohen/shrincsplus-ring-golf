import Uniform2752GiveUpSigning

/-! DRAFT (not compiled; no toolchain). The gated give-up bound in joint form: the key event is
good AND the sign run gives up, at most `1/2^395`. `ready_start` is needed only on good tables:
it is the `ready` field of `Signing`, `∀ x, good (extend D ∅ x.1) → ready ... [] x`, discharged by
`readyStrong_start` inside `signing`. Nothing new about the visit is assumed. -/

namespace Uniform2752.GiveUp
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- Joint form, with the key-event weight kept: `Pr[good] * H ≥ Pr[good ∧ no output]`. -/
theorem gives_up_joint_weighted
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      visit)
    (G : Gate (initialState sub .sign (sk,m)) mark visit lost R.base R.foot)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ signDomain sub sk m lost mark visit,
        (⟨q, hq⟩ : signDomain sub sk m lost mark visit) ∈ R.base)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message (initialState sub .sign (sk,m))))
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        (2^25) 26 h = true) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
  (signing R G loaded inBase sep).joint loaded (by decide) cover

/-- The constant: `Pr[good ∧ gives up] ≤ 1/2^395`. Same arithmetic as the private `frame_tail`. -/
theorem gives_up_joint
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      visit)
    (G : Gate (initialState sub .sign (sk,m)) mark visit lost R.base R.foot)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (inBase : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      ∀ hq : q ∈ signDomain sub sk m lost mark visit,
        (⟨q, hq⟩ : signDomain sub sk m lost mark visit) ∈ R.base)
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      q ∉ Set.range (message (initialState sub .sign (sk,m))))
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        (2^25) 26 h = true) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  refine (gives_up_joint_weighted R G loaded inBase sep cover).trans ?_
  have h : (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (Uniform2752.RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' probEvent_le_one).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

-- Ungated case recovers the old statement: `lost := pure false` makes `good` always true.
#print axioms gives_up_joint_weighted
#print axioms gives_up_joint
end
end Uniform2752.GiveUp
