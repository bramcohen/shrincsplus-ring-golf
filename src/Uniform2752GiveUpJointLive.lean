import Uniform2752GiveUpJointAvg
import Uniform2752ImageLiveInstance

/-!
# The joint give-up bound from a `LiveImage`, and at the 2,752 instance

(Since 29 Dec stated on `legacy2752`, the submission with the earlier `Signer.image`: its
inputs come from `Uniform2752ImageLiveInstance`, which is about that image.)

Statement.
* `gives_up_joint_of_live`: the `LiveImage` twin of `JointAvg.gives_up_joint_of_image`. For
  `I : LiveImage sub sk m lost mark visit (2^25) 26`, `loaded`, and
  `fresh : FreshVisitAvg` (at `signDomain`, with the base and foot of `runReach_of_live I`, rate
  `FreshRetry.ceiling`),
  `Pr[good key ∧ no output | withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ 1/2^395`.
  Same proof: `gives_up_joint_avg` with the `RunReach` of `runReach_of_live`, the `GateCore` from
  `key_of_live` and `family_of_live`, and the cover `joint_cover_of_live`.
* `gives_up_joint_of_live_loaded`: `loaded` replaced by the four loader facts
  (`LoadedOfImage.loaded_of_layout`).
* `gives_up_2752`: at the item-17e instance `ImageLiveInstance.image2752 I` on `legacy2752`, with
  `loaded` discharged by `loaded_2752`. The hypotheses left are the instance's named `Inputs` and
  `fresh` over the actual read sets: base `liftSet D (baseSet lost)` (the key event's footprint) and
  foot `liftSet D (footSet sk m visit p st)` (the non-message queries of runs stopping at `st`).
  `gives_up_2752_sets` records that the base and foot are those sets.

`fresh` is the remaining read input: the average over the digest and the redraw of `retried` at
every strongly ready table, at most `FreshRetry.ceiling`; `Gate.fresh_avg` gives it from the
pointwise `fresh_visit`. It is not a field of `LiveImage`.
Jointly satisfiable: the hypotheses are those of `JointAvg.gives_up_joint_of_image` with the
image interface swapped; the `Inputs` are satisfiable as stated in `Uniform2752ImageLiveInstance`.
-/

namespace Uniform2752.GiveUp
namespace JointLive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLoop Alias29.Images.StartupGuard
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Uniform2752.GiveUp.ImageLive (LiveImage runReach_of_live key_of_live family_of_live
  joint_cover_of_live)
open Uniform2752.GiveUp.ImageAbstract (liftSet)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {Out : Type} {sub : Submission} {sk : SecretKey} {m : Message}
  {lost : OracleComp HashSpec Bool} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The joint give-up bound from a `LiveImage`. -/
theorem gives_up_joint_of_live
    (I : LiveImage sub sk m lost mark visit (2^25) 26)
    (loaded : Loaded (initialState sub .sign (sk,m)) m)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (runReach_of_live I (signDomain sub sk m lost mark visit)).base
      (runReach_of_live I (signDomain sub sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  JointAvg.gives_up_joint_avg
    (runReach_of_live I (signDomain sub sk m lost mark visit))
    { sep := (key_of_live I (signDomain sub sk m lost mark visit)).1
      inBase := (key_of_live I (signDomain sub sk m lost mark visit)).2
      family := fun _ hl => family_of_live I hl }
    loaded fresh (joint_cover_of_live I)

/-- As `gives_up_joint_of_live`, with `loaded` from the loader facts. -/
theorem gives_up_joint_of_live_loaded
    (I : LiveImage sub sk m lost mark visit (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg (D := signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (runReach_of_live I (signDomain sub sk m lost mark visit)).base
      (runReach_of_live I (signDomain sub sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  gives_up_joint_of_live I
    (Alias29.Images.StartupGuard.initial_inputs sub sk m key addr valid small).message fresh

open Uniform2752.GiveUp.ImageLiveInstance (Inputs image2752 baseSet footSet loaded_2752)

/-- The read sets the 2,752 `fresh` is asked over: the key event's footprint and the actual
fail reads. -/
theorem gives_up_2752_sets (I : Inputs sk m lost mark visit) :
    (runReach_of_live (image2752 I) (signDomain legacy2752 sk m lost mark visit)).base =
        liftSet (signDomain legacy2752 sk m lost mark visit) (baseSet lost) ∧
      ∀ p st, (runReach_of_live (image2752 I) (signDomain legacy2752 sk m lost mark visit)).foot
          p st = liftSet (signDomain legacy2752 sk m lost mark visit) (footSet sk m visit p st) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The give-up bound of the 2,752 signer: the named `Inputs` and `fresh` are what is left. -/
theorem gives_up_2752 (I : Inputs sk m lost mark visit)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg
      (D := signDomain legacy2752 sk m lost mark visit)
      (initialState legacy2752 .sign (sk,m)) mark visit lost
      (runReach_of_live (image2752 I) (signDomain legacy2752 sk m lost mark visit)).base
      (runReach_of_live (image2752 I) (signDomain legacy2752 sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (legacy2752.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  gives_up_joint_of_live (image2752 I) (loaded_2752 sk m) fresh

#print axioms gives_up_joint_of_live
#print axioms gives_up_joint_of_live_loaded
#print axioms gives_up_2752_sets
#print axioms gives_up_2752
end
end JointLive
end Uniform2752.GiveUp
