import MinimalReplay2752

namespace Uniform2752InteriorBandSieveMinimalTable1
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
private def computed : List (List (Nat × Nat)) := (eval% replayMinimal 1)

def tab := select3 7 computed

theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧ pick e (rootTri 1 a1) = encT (tab a1 e) := by
  decide +kernel

#print axioms tab_ok
end Uniform2752InteriorBandSieveMinimalTable1
