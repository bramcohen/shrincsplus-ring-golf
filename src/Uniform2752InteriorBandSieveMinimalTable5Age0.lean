import Uniform2752InteriorBandSieveMinimalTable5Data

namespace Uniform2752InteriorBandSieveMinimalTable5
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem age0_ok : ∀ e < 3,
    WF 100000 (tab 0 e) = true ∧ pick e (rootTri 5 0) = encT (tab 0 e) := by
  decide +kernel

end Uniform2752InteriorBandSieveMinimalTable5
