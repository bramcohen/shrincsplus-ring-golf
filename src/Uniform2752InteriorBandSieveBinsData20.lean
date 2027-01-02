import Uniform2752InteriorBandSieveBinsTab

/-! `bins(20)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 20`. -/

namespace Uniform2752InteriorBandSieveBinsData20
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRows 20

theorem rows_good : good 20 rows := good_of_9 20 rows
end Uniform2752InteriorBandSieveBinsData20
