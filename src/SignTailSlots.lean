import SignPathCursor
import VerificationPathSlots

/-! Statement and proofs; built by the lead before landing.

The signer lays the 36 path siblings in a descending strip: the top siblings first, then the three
lower layers, then the owner climb. The verifier lays them in contiguous ascending groups, with
group 0 for the owner climb and groups 1, 2 and 3 for the three lower layers. For every profile the
strip of a lower layer of the signer is the reversed group of the verifier: its start is the length
of the strip minus the end of the group, and its count is the size of the group. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open Lower (Layer byLayer)
set_option autoImplicit false

/-- The verifier group of a lower layer. -/
def lowerGroup (l : Layer) : Fin 5 := byLayer l 3 2 1

theorem slots_reversed : ∀ a b : Fin 2, ∀ l : Layer,
    start ⟨a.val + 2 * b.val, by omega⟩ l =
      36 - (PathSlots.first a b (lowerGroup l) + PathSlots.count a b (lowerGroup l)) ∧
    count ⟨a.val + 2 * b.val, by omega⟩ l = PathSlots.count a b (lowerGroup l) := by
  intro a b l
  revert a b
  cases l <;> decide

theorem owner_reversed : ∀ a b : Fin 2,
    ownerStart ⟨a.val + 2 * b.val, by omega⟩ =
      36 - (PathSlots.first a b 0 + PathSlots.count a b 0) := by
  decide

#print axioms slots_reversed
#print axioms owner_reversed
end Alias29.U2752.Signer.Scan.PathWire
