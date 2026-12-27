import SignTailSlots

/-! Statement and proofs; built by the lead before landing.

The signer strip of a lower layer is the reversed verifier group. The repeat `j` of the group, at
the verifier address `first + j`, is therefore the signer slot `start + (count - 1 - j)`, and the two
slot numbers add up to the last address 35 of the 36 path entries. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open Lower (Layer byLayer)
set_option autoImplicit false

theorem slot_align (a b : Fin 2) (l : Layer) {j : Nat}
    (hj : j < PathSlots.count a b (lowerGroup l)) :
    start ⟨a.val + 2 * b.val, by omega⟩ l +
        (count ⟨a.val + 2 * b.val, by omega⟩ l - 1 - j) =
      35 - (PathSlots.first a b (lowerGroup l) + j) ∧
    PathSlots.first a b (lowerGroup l) + j < 36 := by
  obtain ⟨h1, h2⟩ := slots_reversed a b l
  have fits := PathSlots.fits_group a b (lowerGroup l)
  rw [h1, h2]
  omega

#print axioms slot_align
end Alias29.U2752.Signer.Scan.PathWire
