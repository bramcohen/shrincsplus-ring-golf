import Uniform2752InteriorBandSieveBinsTab

/-! `bins(27)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 27`. -/

namespace Uniform2752InteriorBandSieveBinsData27
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRows 27

theorem rows_good : good 27 rows := good_of_9 27 rows
end Uniform2752InteriorBandSieveBinsData27
