import ImageShortValid
import ShrincsGolf.Statements

/-! UNTESTED. `Submission.Admission` transports to a submission with the same layout, a no larger
signature, image data lengths no larger and byte sizes that fit. -/

namespace ShrincsGolf

theorem Submission.admission_of_shorter {submission submission' : Submission}
    (h : submission.Admission) (hl : submission'.layout = submission.layout)
    (hs : submission'.sizes.signature ≤ submission.sizes.signature)
    (hd : ∀ program, (submission'.image program).data.length ≤
      (submission.image program).data.length)
    (hsz : ∀ program, (submission'.image program).byteSize < MAX_PROGRAM_BYTES) :
    submission'.Admission := by
  refine ⟨?_, fun program => ?_⟩
  · have := h.1
    unfold Sizes.Valid at *
    omega
  · have hp := h.2 program
    rw [hl]
    exact Riscv.Image.valid_of_shorter_data hp hs (hd program) (hsz program)

#print axioms Submission.admission_of_shorter
end ShrincsGolf
