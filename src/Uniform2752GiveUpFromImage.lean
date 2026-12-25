import Uniform2752GateAvg
import Uniform2752ImageAbstract
import FreshRetry2752

/-! DRAFT, not compiled (no toolchain). `gives_up_of_image`: the give-up bound of
`Uniform2752.GiveUp.Avg2.gives_up_gate_avg`, from a `CandidateImage` at `fuel := 2^25`.

Discharged here (pattern of `gives_up_job_gate` in `Uniform2752GiveUpReady`):
* `sub`, `covers`: `Finset.subset_union_left/right` for the table `tableOf s m mark visit`;
* `loc`: `Uniform2752.Loop.local_loop` with `message_eq loaded` and `family_of_image`;
* `ready_start`: `readyStrong_start` with `good` from `nolost`;
* the `RunReach`: `runReach_of_image`; `sep`, `inBase`: `key_of_image`; `family`: `family_of_image`;
* `small`: `FreshRetry.ceiling_retry` (`ceiling j <= 26/10^12`) and `norm_num`.

Hypotheses that remain: `loaded`, `nolost` (the key event never happens; `loc` and `ready_start` of
`gives_up_gate_avg` are asked at EVERY hash/table, while `family_of_image` and `good` hold only
outside the key event, so they cannot come from `CandidateImage` for a real `lost`; the joint form
`Signing.joint` asks them only on good tables) and `fresh` (`FreshVisitAvg` at `FreshRetry.ceiling`,
not provided by `CandidateImage`; `Gate.fresh_avg` gives it from the pointwise `fresh_visit`). -/

namespace Uniform2752.GiveUp
namespace GiveUpImage
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

section
variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- `small` for `FreshRetry.ceiling`. -/
theorem small_ceiling : ∀ j : ℕ, j < 26 → Uniform2752.FreshRetry.ceiling j ≤ 1/10^10 :=
  fun _ hj => (Uniform2752.FreshRetry.ceiling_retry hj).trans (by norm_num)

/-- The give-up bound of `gives_up_gate_avg` from a `CandidateImage`. -/
theorem gives_up_of_image
    (I : Uniform2752.GiveUp.ImageAbstract.CandidateImage sub sk m lost mark visit (2^25) 26)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (nolost : ∀ h : Hash, evalWithAnswerFn h lost = false)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := tableOf (initialState sub .sign (sk,m)) m mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (tableOf (initialState sub .sign (sk,m)) m mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (tableOf (initialState sub .sign (sk,m)) m mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun o : Option Out => o.isNone = true |
        withRandomOracle (RetryPrefix.seeded (job mark visit) m (initialState sub .sign (sk,m))
          (2^25) 26)] ≤
      ENNReal.ofReal ((1/2^395 : ℚ) : ℝ) := by
  have len : 2^25 ≤ 2^64 := by decide +kernel
  have key := Uniform2752.GiveUp.ImageAbstract.key_of_image I
    (tableOf (initialState sub .sign (sk,m)) m mark visit)
  have GA : Uniform2752.GiveUp.Avg2.GateAvg (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (tableOf (initialState sub .sign (sk,m)) m mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (tableOf (initialState sub .sign (sk,m)) m mark visit)).foot
      Uniform2752.FreshRetry.ceiling :=
    { sep := key.1
      inBase := key.2
      family := fun h hl => Uniform2752.GiveUp.ImageAbstract.family_of_image I hl
      fresh_avg := fresh }
  exact Uniform2752.GiveUp.Avg2.gives_up_gate_avg
    (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
      (tableOf (initialState sub .sign (sk,m)) m mark visit))
    GA loaded Finset.subset_union_left Finset.subset_union_right
    (fun h => Uniform2752.Loop.local_loop (job mark visit) m (initialState sub .sign (sk,m)) len
      (fun r => Uniform2752.Loop.message_eq loaded r) h
      (Uniform2752.GiveUp.ImageAbstract.family_of_image I (nolost h)))
    (fun x => Uniform2752.GiveUp.readyStrong_start (initialState sub .sign (sk,m)) mark visit _
      x (nolost _))
    small_ceiling

end

#print axioms small_ceiling
#print axioms gives_up_of_image
end
end GiveUpImage
end Uniform2752.GiveUp
