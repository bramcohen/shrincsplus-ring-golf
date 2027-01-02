import Uniform2752InteriorBandSieveMinimalTable5Data

namespace Uniform2752InteriorBandSieveMinimalTable5
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem age6_ok : ∀ e < 3,
    WF 100000 (tab 6 e) = true ∧ pick e (rootTri 5 6) = encT (tab 6 e) := by
  decide +kernel

end Uniform2752InteriorBandSieveMinimalTable5
