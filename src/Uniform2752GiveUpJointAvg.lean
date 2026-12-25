import Uniform2752GateAvg
import Uniform2752ImageAbstract
import FreshRetry2752

/-! DRAFT, not compiled (no toolchain). The joint give-up bound from a `CandidateImage`, with the
average `FreshVisitAvg` at `FreshRetry.ceiling` in place of the pointwise `fresh_visit`.

THEOREM `gives_up_joint_of_image`: for `I : CandidateImage sub sk m lost mark visit (2^25) 26`,
`loaded`, and `fresh : FreshVisitAvg` (at `signDomain`, with the base and foot of
`runReach_of_image I`, rate `FreshRetry.ceiling`),
`Pr[good key ∧ no output | withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ 1/2^395`.
There is no `nolost`: the gated fields `reads` and `ready` of `Signing` are asked only where the key
event did not happen, and `fresh` only at `ReadyStrong` tables.

Lemmas here: `candidate_strong_avg_avg` (the `avg` argument of `rates_avg` from `FreshVisitAvg`),
`signing_avg` (`signing` over `GateCore` + `FreshVisitAvg`), `gives_up_joint_avg_weighted`,
`gives_up_joint_avg`, `gives_up_joint_of_image`.

Remaining hypotheses: `loaded` and `fresh`. `fresh` is NOT given by `CandidateImage`; it is the
average over the digest and the redraw of `retried` of the comparison frame at every strongly ready
table of `signDomain` (`FreshVisitAvg` unfolded), at most `FreshRetry.ceiling` of the history length.
Nothing else is assumed. -/

namespace Uniform2752.GiveUp
namespace JointAvg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint stream seed message index

section
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}
variable (R : RunReach (D := D) s visit) (G : Uniform2752.GiveUp.Avg2.GateCore s mark visit lost R.base)
  (loaded : Loaded s m)

/-- The `avg` argument of `rates_avg` for `candidate_strong_avg`, from `FreshVisitAvg` at the ceiling. -/
theorem candidate_strong_avg_avg
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg s mark visit lost R.base R.foot
      Uniform2752.FreshRetry.ceiling) :
    ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      (Uniform2752.GiveUp.Avg2.candidate_strong_avg R G loaded).ready (n+1) (k+1) fs x →
      (𝔼 o : Refresh.Fresh D,
        retried (Refresh.frame (job mark visit) s n fs
          ((Uniform2752.GiveUp.Avg2.candidate_strong_avg R G loaded).locked fs) x o)) ≤ 1/10^10 := by
  intro n k fs x hr
  have hr' := (Uniform2752.GiveUp.Avg2.candidate_strong_avg_ready R G loaded (n+1) (k+1) fs x).1 hr
  rw [Uniform2752.GiveUp.Avg2.candidate_strong_avg_locked R G loaded fs]
  exact (Uniform2752.GiveUp.Avg2.FreshVisitAvg.flat fresh) n k fs x hr'

end

section
variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- `signing` over `GateCore` and `FreshVisitAvg`: `sep`, `inBase` are fields of the core. -/
def signing_avg
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      visit)
    (G : Uniform2752.GiveUp.Avg2.GateCore (initialState sub .sign (sk,m)) mark visit lost R.base)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (initialState sub .sign (sk,m)) mark visit lost
      R.base R.foot Uniform2752.FreshRetry.ceiling) :
    Uniform2752.RetryPrefix.Signing sub sk m lost (job mark visit) (2^25) 26 where
  domain := signDomain sub sk m lost mark visit
  pool_in := fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  covers := Finset.subset_union_right
  sep := G.sep
  reads := fun h hl => G.family h hl
  access := (Uniform2752.GiveUp.Avg2.candidate_strong_avg R G loaded).access
  ready := fun x hx =>
    readyStrong_start (initialState sub .sign (sk,m)) mark visit
      (fun x => evalWithAnswerFn (extend (signDomain sub sk m lost mark visit) ∅ x.1) lost = false)
      x hx
  keep := by
    intro x _ y same q hq
    have same' : Refresh.Free (lockedRun (initialState sub .sign (sk,m)) R.base R.foot [])
        (2^25) x y := same
    have kept : Refresh.Kept (lockedRun (initialState sub .sign (sk,m)) R.base R.foot []) q :=
      fun hq' => Set.mem_union_left _ (Set.mem_union_left _ (G.inBase q hq hq'))
    exact (same'.extend_eq kept).symm
  moves := Uniform2752.GiveUp.Avg2.moves_avg
    (Uniform2752.GiveUp.Avg2.candidate_strong_avg R G loaded) loaded
  rates := Uniform2752.GiveUp.Avg2.rates_avg
    (Uniform2752.GiveUp.Avg2.candidate_strong_avg R G loaded) loaded
    (candidate_strong_avg_avg R G loaded fresh)

/-- Joint form with the key-event weight kept, over `GateCore` and `FreshVisitAvg`. -/
theorem gives_up_joint_avg_weighted
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      visit)
    (G : Uniform2752.GiveUp.Avg2.GateCore (initialState sub .sign (sk,m)) mark visit lost R.base)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (initialState sub .sign (sk,m)) mark visit lost
      R.base R.foot Uniform2752.FreshRetry.ceiling)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        (2^25) 26 h = true) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] *
        ENNReal.ofReal (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) :=
  _root_.Uniform2752.RetryPrefix.Signing.joint (signing_avg R G loaded fresh) loaded
    (by decide +kernel) cover

/-- The constant: `Pr[good ∧ gives up] ≤ 1/2^395`. Same arithmetic as `gives_up_joint` on main. -/
theorem gives_up_joint_avg
    (R : RunReach (D := signDomain sub sk m lost mark visit) (initialState sub .sign (sk,m))
      visit)
    (G : Uniform2752.GiveUp.Avg2.GateCore (initialState sub .sign (sk,m)) mark visit lost R.base)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (initialState sub .sign (sk,m)) mark visit lost
      R.base R.foot Uniform2752.FreshRetry.ceiling)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk,m))).output = none →
      Uniform2752.RetryPrefix.gaveUp (job mark visit) m (initialState sub .sign (sk,m))
        (2^25) 26 h = true) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 := by
  refine (gives_up_joint_avg_weighted R G loaded fresh cover).trans ?_
  have h : (Uniform2752.RetryH.H (1 - 1/120000) (1/10^10) (2^25) 26 : ℝ) ≤ ((1/2^395 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (Uniform2752.RetryH.tail _ _ (by norm_num) le_rfl (by norm_num) le_rfl)
  refine (mul_le_of_le_one_left' probEvent_le_one).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ?_)
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

/-- The joint give-up bound from a `CandidateImage`: no `nolost`; the hypotheses left are `loaded`
and the average `fresh` (see the header). -/
theorem gives_up_joint_of_image
    (I : Uniform2752.GiveUp.ImageAbstract.CandidateImage sub sk m lost mark visit (2^25) 26)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (signDomain sub sk m lost mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (signDomain sub sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  gives_up_joint_avg
    (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I (signDomain sub sk m lost mark visit))
    { sep := (Uniform2752.GiveUp.ImageAbstract.key_of_image I
        (signDomain sub sk m lost mark visit)).1
      inBase := (Uniform2752.GiveUp.ImageAbstract.key_of_image I
        (signDomain sub sk m lost mark visit)).2
      family := fun h hl => Uniform2752.GiveUp.ImageAbstract.family_of_image I hl }
    loaded fresh (Uniform2752.GiveUp.ImageAbstract.joint_cover_of_image I)

end

#print axioms candidate_strong_avg_avg
#print axioms signing_avg
#print axioms gives_up_joint_avg_weighted
#print axioms gives_up_joint_avg
#print axioms gives_up_joint_of_image
end
end JointAvg
end Uniform2752.GiveUp
