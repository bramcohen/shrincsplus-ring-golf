import Uniform2752InteriorBandSieveBinsTab

/-! `bins(22)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 22`. -/

namespace Uniform2752InteriorBandSieveBinsData22
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRowsCached 22

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 22

theorem rows_good : good 22 rows := good_cached_of_9 22 rows packedWeights
end Uniform2752InteriorBandSieveBinsData22
