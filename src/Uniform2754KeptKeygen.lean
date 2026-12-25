import Uniform2754ImagesKeptEvaluate

/-! The `keygen` premise of `Submission.completeness_of_sign_tail` for the ideal programs
`Kept.programs z`: the ideal key effect returns some key for every hash and secret key.
`Total z` is the statement; it is not a theorem of `Kept` because `z.key` is a field of the
abstract `Code`, so it is proved for a concrete `key`.  As in `Uniform2754KeptVerifySign`, the
premise of `completeness_of_sign_tail` is about `s.run`: `keygen_of_image` is the step from
the ideal programs `P` to the machine image under `image : machinePrograms s = P`. -/
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
set_option autoImplicit false
noncomputable section

variable {S : Type} (z : Code S)

/-- The ideal key effect returns some public key for every hash and secret key. -/
def Total : Prop :=
  ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey, evalWithAnswerFn h (z.key sk) = some pk

theorem programs_keygen (hz : Total z) (h : Hash) (sk : SecretKey) :
    ∃ pk : PublicKey, evalWithAnswerFn h (programs z .keygen sk) = some pk :=
  hz h sk

/-- Totality from a closed form: if the result of `z.key sk` under `h` is `g h sk`. -/
theorem total_of_value (g : Hash → SecretKey → PublicKey)
    (hg : ∀ (h : Hash) (sk : SecretKey), evalWithAnswerFn h (z.key sk) = some (g h sk)) :
    Total z :=
  fun h sk => ⟨g h sk, hg h sk⟩

end
end Alias29.U2754.Images.Kept

namespace Alias29.U2754.Images
open ShrincsGolf OracleComp Alias29.Contest
set_option autoImplicit false

/-- The `keygen` premise of `completeness_of_sign_tail` for `s`, from the ideal programs. -/
theorem keygen_of_image (s : Submission) (P : Programs s.sizes)
    (image : machinePrograms s = P)
    (ideal : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk) :
    ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk := by
  intro h sk
  obtain ⟨pk, hpk⟩ := ideal h sk
  refine ⟨pk, ?_⟩
  rw [← image] at hpk
  simpa [machinePrograms, evalWithAnswerFn_map] using hpk

end Alias29.U2754.Images
