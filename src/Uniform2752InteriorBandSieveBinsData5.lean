import Uniform2752InteriorBandSieveBinsTab
import Uniform2752InteriorBandSieveBinsData5Rows
import Uniform2752InteriorBandSieveBinsData5Eta0
import Uniform2752InteriorBandSieveBinsData5Eta1
import Uniform2752InteriorBandSieveBinsData5Eta2

/-! `bins(5)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 5`. -/

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option maxHeartbeats 400000

theorem rows_good : good 5 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

#print axioms rows_good

end Uniform2752InteriorBandSieveBinsData5
