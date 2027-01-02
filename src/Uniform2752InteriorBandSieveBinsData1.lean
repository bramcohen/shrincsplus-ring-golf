import Uniform2752InteriorBandSieveBinsTab

/-! `bins(1)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 1`. -/

namespace Uniform2752InteriorBandSieveBinsData1
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 1

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 1

theorem rows_good : good 1 rows := good_cached_of_9 1 rows packedWeights
end Uniform2752InteriorBandSieveBinsData1
