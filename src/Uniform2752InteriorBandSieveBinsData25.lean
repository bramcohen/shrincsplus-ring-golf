import Uniform2752InteriorBandSieveBinsTab

/-! `bins(25)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 25`. -/

namespace Uniform2752InteriorBandSieveBinsData25
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRows 25

theorem rows_good : good 25 rows := good_of_9 25 rows
end Uniform2752InteriorBandSieveBinsData25
