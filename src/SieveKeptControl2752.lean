import Uniform2752InteriorBandSieveShortData

namespace SieveKeptControl2752
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveShortData

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

theorem c5 : chunkA arcsL 5 = sl5 := by decide +kernel

#print axioms c5

end SieveKeptControl2752
