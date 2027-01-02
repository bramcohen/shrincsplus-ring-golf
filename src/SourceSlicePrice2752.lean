import SourceSliceRead2752

/-! SourceLean2752.md, A single choice of powers in a histogram packet. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset _root_.Uniform2754.ChainRimPack
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 65536

def sliceNumerator (L : Catalogue) (short : Bool) (q l t j : ℕ) (m : Fin 16) :=
  ((List.finRange 16).map fun x =>
    let s := mixSign m x
    if s = 0 then 0 else s * ((L x).column short q l t j : ℤ)).sum

theorem sliceNumerator_eq : sliceNumerator = numerator := by
  funext L short q l t j m
  have e (x : Fin 16) :
      (if mixSign m x = 0 then 0 else mixSign m x * ((L x).column short q l t j : ℤ)) =
      mixSign m x * (wordLimb ((L x).read short q) (j+cell q l t) : ℤ) := by
    by_cases h : mixSign m x = 0 <;> simp [h, Bucket.column_eq]
  simp only [sliceNumerator, numerator, signedAt, e]

def sliceSplit (a b : Catalogue) (short : Bool) (w unit q l t j : ℕ)
    (m : Fin 16) (z : Bool) :=
  upwards (lane (sliceNumerator a short q l t j m) (sliceNumerator b short q l t j m) z)
    (laneScale (unitScale w q l t) z) unit

def sliceFinal (a : Catalogue) (w unit q l t j : ℕ) (m : Fin 16) :=
  upwards (sliceNumerator a false q l t j m) (unitScale w q l t) unit

theorem sliceSplit_eq : sliceSplit = splitPrice := by
  funext a b short w unit q l t j m z
  simp only [sliceSplit, splitPrice, sliceNumerator_eq]

theorem sliceFinal_eq : sliceFinal = finalCost := by
  funext a w unit q l t j m
  simp only [sliceFinal, finalCost, sliceNumerator_eq]

#print axioms sliceNumerator_eq
#print axioms sliceSplit_eq
#print axioms sliceFinal_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
