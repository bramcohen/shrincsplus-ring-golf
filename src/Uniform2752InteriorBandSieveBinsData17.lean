import Uniform2752InteriorBandSieveBinsTab

/-! `bins(17)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 17`. -/

namespace Uniform2752InteriorBandSieveBinsData17
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 17

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 17

theorem rows_good : good 17 rows := good_cached_of_9 17 rows packedWeights
end Uniform2752InteriorBandSieveBinsData17
