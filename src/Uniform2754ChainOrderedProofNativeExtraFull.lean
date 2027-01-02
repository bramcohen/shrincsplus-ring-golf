import Uniform2754ChainOrderedProofNativeExtraHub

/-! Cut 2 replacement for NativeExtraFull: reuses result8 (a+r ≤ 29 List DP) from Alias29EndFull,
eliminating the 5 private NativeExtraOut0..24 files.
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd.Extra

def result (i l : Nat) : Int := result8 i l

theorem resultEq (i l : Nat) : result i l = result8 i l := rfl

#print axioms resultEq
end Alias29.FastEnd.Extra
