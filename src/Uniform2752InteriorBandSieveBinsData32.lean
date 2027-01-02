import Uniform2752InteriorBandSieveBinsTab

/-! `bins(32)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 32`. -/

namespace Uniform2752InteriorBandSieveBinsData32
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

noncomputable def rows : Rows := [
]

open scoped FastLit in
private noncomputable def packedWeights : List Nat := eval% weights 32

theorem rows_good : good 32 rows := good_cached_of_9 32 rows packedWeights
end Uniform2752InteriorBandSieveBinsData32
