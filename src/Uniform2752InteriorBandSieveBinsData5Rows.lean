import Uniform2752InteriorBandSieveBinsGenerate

/-! Regenerate the sparse rows from the checked aggregates. -/

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
noncomputable def rows : Rows := eval% generateBins 5

end Uniform2752InteriorBandSieveBinsData5
