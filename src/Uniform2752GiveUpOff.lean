import Uniform2752LoadedOfImage
import Uniform2752FreshFromQuotes2

/-! DRAFT, not compiled (no toolchain). `gives_up_joint_of_image_loaded` with the hypothesis
`fresh` replaced by the three conditions of `FreshQuotes2` (`FootAvoidsFailedOff`,
`FootMissesSeedOff`, `RowsCoverOff`), through `FreshQuotes2.fresh_of_weak`. All three are stated on
the base and the footprint of `runReach_of_image I (signDomain ..)`. -/

namespace Uniform2752.GiveUp
namespace Off
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Images.StartupGuard
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- The 1/2^395 joint give-up bound from the image, the submission facts of the loader, and the
three off-base row conditions in place of `FreshVisitAvg`. -/
theorem gives_up_joint_of_image_off {Out : Type} {sub : Submission} {sk : SecretKey}
    {m : Message} {lost : OracleComp HashSpec Bool} {mark : Uniform2752.Digest.Mark}
    {visit : Salt → BitVec 256 → Uniform2752.Digest.Place →
      OracleComp HashSpec (Uniform2754.Calls.Digest.Stage ⊕ Out)}
    (I : Uniform2752.GiveUp.ImageAbstract.CandidateImage sub sk m lost mark visit (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (hfoot : Uniform2752.GiveUp.FreshQuotes2.FootAvoidsFailedOff
      (D := Uniform2752.GiveUp.signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).foot)
    (hseed : Uniform2752.GiveUp.FreshQuotes2.FootMissesSeedOff
      (D := Uniform2752.GiveUp.signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).foot)
    (rows : Uniform2752.GiveUp.FreshQuotes2.RowsCoverOff
      (D := Uniform2752.GiveUp.signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).foot) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  Uniform2752.GiveUp.JointAvgLoaded.gives_up_joint_of_image_loaded I key addr valid small
    (Uniform2752.GiveUp.FreshQuotes2.fresh_of_weak hfoot hseed rows)

#print axioms gives_up_joint_of_image_off
end
end Off
end Uniform2752.GiveUp
