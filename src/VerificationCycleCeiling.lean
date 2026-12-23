import ShrincsGolf.Statements

/-! UNTESTED. For signature size 2753 the certificate's cycle ceiling `C ≤ signature * 200` is
exactly `C ≤ 550600`. -/

namespace ShrincsGolf

theorem Submission.verificationCycleCeiling_iff (submission : Submission)
    (hs : submission.sizes.signature = 2753) (C : Nat) :
    C ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ↔ C ≤ 550600 := by
  unfold VERIFICATION_CYCLES_PER_BYTE
  omega

#print axioms Submission.verificationCycleCeiling_iff
end ShrincsGolf
