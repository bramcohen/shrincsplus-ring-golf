import Uniform2752InteriorBandSieveBinsTab

/-! `bins(16)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 16`. -/

namespace Uniform2752InteriorBandSieveBinsData16
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRows 16

theorem rows_good : good 16 rows := good_of_9 16 rows
end Uniform2752InteriorBandSieveBinsData16
