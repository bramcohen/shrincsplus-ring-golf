import Layout2753Valid
import ShrincsGolf.Statements

/-! UNTESTED. For signature size 2753 and the layout secret key 0, public key 32, message 48,
signature 80, `Submission.Admission` is exactly the size limit on each program image; no code or
data array is unfolded. -/

namespace ShrincsGolf

theorem Submission.admission_2753_iff (submission : Submission)
    (hm : submission.layout.message = 48) (hk : submission.layout.secretKey = 0)
    (hp : submission.layout.publicKey = 32) (hg : submission.layout.signature = 80)
    (hs : submission.sizes.signature = 2753) :
    submission.Admission ↔
      ∀ program, (submission.image program).byteSize < MAX_PROGRAM_BYTES := by
  constructor
  · rintro ⟨_, h⟩ program
    exact (h program).1
  · intro h
    refine ⟨?_, fun program => ⟨h program, ?_⟩⟩
    · unfold Sizes.Valid MAX_SIGNATURE_BYTES
      omega
    · exact Riscv.layoutValid_2753 submission.layout submission.sizes (submission.image program)
        hm hk hp hg hs (h program)

#print axioms Submission.admission_2753_iff
end ShrincsGolf
