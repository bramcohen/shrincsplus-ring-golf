import SignLogCapTermination2752
import SignLogAdmission2752
import VerifierLimits2752

/-! See docs/reduction/SignLogCapSubmission2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open SignerLog (sub)
set_option autoImplicit false
set_option maxRecDepth 12000

theorem verify_terminates (h : Hash) (x : ShrincsGolf.Input sub.sizes .verify) :
    (evalWithAnswerFn h (sub.run .verify x)).cycles < CYCLE_LIMIT :=
  (Verifier.LayerBudget.limits_proved Keygen.Image2752.image SignerLog.image).2.2.2 h x

theorem sub_termination {A : Type} {b : Keygen.Budget} {d : Keygen.Plan A}
    (key : ∀ sk, Keygen.Local images2752 b d sk) (fit : b.bound < CYCLE_LIMIT)
    (sign : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Local sub h x) : sub.Termination :=
  termination sub (Keygen.total_and_terminates (fun sk => SignerLog.key_local (key sk)) fit).2
    sign verify_terminates

theorem reference_termination {A : Type} {d : Keygen.Plan A}
    (key : ∀ sk, Keygen.Local images2752 Keygen.reference d sk)
    (sign : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Local sub h x) : sub.Termination :=
  sub_termination key (lt_of_le_of_lt Keygen.reference_bounds.2.1 Keygen.reference_bounds.2.2) sign

theorem evidence_termination {A : Type} (key : KeyEvidence images2752 A)
    (sign : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Local sub h x) : sub.Termination :=
  sub_termination key.path key.fits sign

#print axioms verify_terminates
#print axioms sub_termination
#print axioms reference_termination
#print axioms evidence_termination
end Alias29.U2752.LogCap
