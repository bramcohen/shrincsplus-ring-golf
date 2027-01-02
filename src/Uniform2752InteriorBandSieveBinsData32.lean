import Uniform2752InteriorBandSieveBinsTab

/-! `bins(32)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 32`. -/

namespace Uniform2752InteriorBandSieveBinsData32
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def rows : Rows := [
]

theorem rows_good : good 32 rows := good_of_9 32 rows
end Uniform2752InteriorBandSieveBinsData32
