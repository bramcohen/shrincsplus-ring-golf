import Uniform2752InteriorBandSieveMinimalSparse
import Uniform2752InteriorBandSieveMinimalTable5Age0
import Uniform2752InteriorBandSieveMinimalTable5Age1
import Uniform2752InteriorBandSieveMinimalTable5Age2
import Uniform2752InteriorBandSieveMinimalTable5Age3
import Uniform2752InteriorBandSieveMinimalTable5Age4
import Uniform2752InteriorBandSieveMinimalTable5Age5
import Uniform2752InteriorBandSieveMinimalTable5Age6

/-! The exact `minimal()` counts with last age `z1 = 5`, packed via
ImageStreamCodec2752 + `eval%`, and the check that they pack to the dense root numbers. -/

namespace Uniform2752InteriorBandSieveMinimalTable5
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse

theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧ pick e (rootTri 5 a1) = encT (tab a1 e) := by
  intro a1 ha e he
  rcases (by omega : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 ∨ a1 = 5 ∨ a1 = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact age0_ok e he
  · exact age1_ok e he
  · exact age2_ok e he
  · exact age3_ok e he
  · exact age4_ok e he
  · exact age5_ok e he
  · exact age6_ok e he

end Uniform2752InteriorBandSieveMinimalTable5
