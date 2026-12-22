import Uniform2754LightRootPacked
import Uniform2754LightModePair

/-! UNTESTED. Build the packed root matrices from three paired computations instead of six: one
`modeMatrixPair` for the unpaid tags 2 and 3 (`out = false`), one for the paid tags 2 and 3 (`out = true`),
and one `modeMatrixLow` for the paid tags 0 and 1. `pairedPacked_valid` is `Packed.Valid` from the pair
projections. No `sorry`. -/
namespace Uniform2754.LightRootRead
open Uniform2754.LightMode

def pairedPacked : Packed :=
  let lo := modeMatrixPair 16 0 0 0 (2^512) (2^14848) 28 false false false
  let hi := modeMatrixPair 16 0 0 0 (2^512) (2^14848) 28 false false true
  let hl := modeMatrixLow 16 0 0 0 (2^512) (2^14848) 28 false false true
  ⟨lo.1, lo.2, hl.1, hl.2, hi.1, hi.2⟩

theorem pairedPacked_valid : pairedPacked.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact modeMatrixPair_fst 16 0 0 0 (2^512) (2^14848) 28 false false false
  · exact modeMatrixPair_snd 16 0 0 0 (2^512) (2^14848) 28 false false false
  · exact modeMatrixLow_fst 16 0 0 0 (2^512) (2^14848) 28 false false true
  · exact modeMatrixLow_snd 16 0 0 0 (2^512) (2^14848) 28 false false true
  · exact modeMatrixPair_fst 16 0 0 0 (2^512) (2^14848) 28 false false true
  · exact modeMatrixPair_snd 16 0 0 0 (2^512) (2^14848) 28 false false true

theorem pairedPacked_read (k s : Nat) (h : Bool) (t : Nat) (ht : t < 4) (live : h = true ∨ 2 ≤ t) :
    pairedPacked.read k s h t = rootRead k s h t :=
  Packed.read_eq pairedPacked_valid k s h t ht live

#print axioms pairedPacked_valid
#print axioms pairedPacked_read
end Uniform2754.LightRootRead
