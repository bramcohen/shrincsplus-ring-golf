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

/-- The per-hash agreement of the ideal programs `P` with the machine runs of `s`: for every
hash, program and input, `P` evaluates to the output of the run.  This is all that the
`keygen` and `verify_sign` steps use. -/
def Agrees (s : Submission) (P : Programs s.sizes) : Prop :=
  ∀ (h : Hash) (p : Program) (x : ShrincsGolf.Input s.sizes p),
    evalWithAnswerFn h (P p x) = (evalWithAnswerFn h (s.run p x)).output

/-- Equality of the program terms gives the per-hash agreement. -/
theorem agrees_of_image (s : Submission) (P : Programs s.sizes)
    (image : machinePrograms s = P) : Agrees s P := by
  intro h p x
  rw [← image]
  simp [machinePrograms, evalWithAnswerFn_map]

/-- The `keygen` premise of `completeness_of_sign_tail` for `s`, from the per-hash agreement. -/
theorem keygen_of_agrees (s : Submission) (P : Programs s.sizes) (agrees : Agrees s P)
    (ideal : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk) :
    ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk := by
  intro h sk
  obtain ⟨pk, hpk⟩ := ideal h sk
  exact ⟨pk, (agrees h .keygen sk).symm.trans hpk⟩

/-- The `keygen` premise of `completeness_of_sign_tail` for `s`, from the ideal programs. -/
theorem keygen_of_image (s : Submission) (P : Programs s.sizes)
    (image : machinePrograms s = P)
    (ideal : ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      evalWithAnswerFn h (P .keygen sk) = some pk) :
    ∀ (h : Hash) (sk : SecretKey), ∃ pk : PublicKey,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk :=
  keygen_of_agrees s P (agrees_of_image s P image) ideal

end Alias29.U2754.Images
