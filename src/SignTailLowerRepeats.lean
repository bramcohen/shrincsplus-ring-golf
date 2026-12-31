import SignTailSlots
import VerifierPathGroups

/-! Statement and proofs; built by the lead before landing.

The signer's count for a lower layer is one more than the verifier's repeat
count of the matching group. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open Lower (Layer byLayer)
set_option autoImplicit false

theorem lower_repeats (k : Fin 4) (l : Layer) :
    1 + Alias29.U2752.Verifier.PathBudget.repeats k (lowerGroup l) = count k l := by
  revert k
  cases l <;> decide

#print axioms lower_repeats
end Alias29.U2752.Signer.Scan.PathWire
