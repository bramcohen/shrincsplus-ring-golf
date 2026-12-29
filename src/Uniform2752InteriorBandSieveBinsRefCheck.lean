import Uniform2752InteriorBandSieveBinsRef
import Uniform2752InteriorBandSieveMinimalLookup

/-! `agg` (minimal times fee) against the Python at four points, read through
`minimal_fast`. -/

namespace Uniform2752InteriorBandSieveBinsRefCheck
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveMinimalLookup

theorem agg_fast (m eta' g col : Nat) : agg m eta' g col = boxSum fun a1 z1 e =>
    if eta a1 z1 = eta' ∧ 7 * e + z1 = col then minFast m g a1 z1 e * fee a1 z1 else 0 := by
  simp only [agg, minimal_fast]

theorem agg0 : agg 19 0 42 20 = 163176240343347 := by
  rw [agg_fast]; decide +kernel
theorem agg1 : agg 19 0 44 20 = 159545894358186 := by
  rw [agg_fast]; decide +kernel
theorem agg2 : agg 0 2 128 14 = 91 := by
  rw [agg_fast]; decide +kernel
theorem agg3 : agg 3 0 0 15 = 0 := by
  rw [agg_fast]; decide +kernel

end Uniform2752InteriorBandSieveBinsRefCheck
