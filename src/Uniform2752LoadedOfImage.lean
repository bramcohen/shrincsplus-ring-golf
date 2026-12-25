import Uniform2752GiveUpJointAvg
import SignStartupGuard

/-! DRAFT, not compiled (no toolchain). Where `loaded` comes from.

`Uniform2752.Loop.Loaded s m` says: the four 64-bit words at addresses 48, 56, 64, 72 of the
memory of `s` are the four little-endian words of the message `m`. At the signing start state
`s = initialState sub .sign (sk,m)` this is a consequence of the loader, from four facts about the
SUBMISSION (not about `CandidateImage` or `SignerSpec`, which mention neither the layout nor the
byte size): the message offset is 48, the layout is valid for the sign image, the sign image is
small, and (as `initial_inputs` also asks) the key offset is 0.  `loaded_of_layout` is the
one-line proof, the same as `Uniform2752.Loop` (LoopTape) uses.

`gives_up_joint_of_image_loaded` is `gives_up_joint_of_image` with `loaded` replaced by those four
submission facts; they are the same `key addr valid small` that `Signing.sign_failure_le` takes.

Nothing is added to `CandidateImage` or `SignerSpec`. -/

namespace Uniform2752.GiveUp
namespace JointAvgLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Images.StartupGuard
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- `Loaded` at the signing start state, from the loader and the standard layout. -/
theorem loaded_of_layout (sub : Submission) (sk : SecretKey) (m : Message)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES) :
    Uniform2752.Loop.Loaded (initialState sub .sign (sk,m)) m :=
  (Alias29.Images.StartupGuard.initial_inputs sub sk m key addr valid small).message

/-- `gives_up_joint_of_image` without the `loaded` hypothesis: the submission facts of the loader
replace it. -/
theorem gives_up_joint_of_image_loaded {Out : Type} {sub : Submission} {sk : SecretKey}
    {m : Message} {lost : OracleComp HashSpec Bool} {mark : Uniform2752.Digest.Mark}
    {visit : Salt → BitVec 256 → Uniform2752.Digest.Place →
      OracleComp HashSpec (Uniform2754.Calls.Digest.Stage ⊕ Out)}
    (I : Uniform2752.GiveUp.ImageAbstract.CandidateImage sub sk m lost mark visit (2^25) 26)
    (key : sub.layout.secretKey = 0) (addr : sub.layout.message = 48)
    (valid : LayoutValid sub.layout sub.sizes (sub.image .sign))
    (small : (sub.image .sign).byteSize < MAX_PROGRAM_BYTES)
    (fresh : Uniform2752.GiveUp.Avg2.FreshVisitAvg
      (D := Uniform2752.GiveUp.signDomain sub sk m lost mark visit)
      (initialState sub .sign (sk,m)) mark visit lost
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).base
      (Uniform2752.GiveUp.ImageAbstract.runReach_of_image I
        (Uniform2752.GiveUp.signDomain sub sk m lost mark visit)).foot
      Uniform2752.FreshRetry.ceiling) :
    Pr[fun z => z.1 = false ∧ z.2.output = none |
      withRandomOracle (withKeyEvent lost (sub.run .sign (sk,m)))] ≤ (1 : ENNReal) / 2^395 :=
  Uniform2752.GiveUp.JointAvg.gives_up_joint_of_image I
    (loaded_of_layout sub sk m key addr valid small) fresh

#print axioms loaded_of_layout
#print axioms gives_up_joint_of_image_loaded
end
end JointAvgLoaded
end Uniform2752.GiveUp
