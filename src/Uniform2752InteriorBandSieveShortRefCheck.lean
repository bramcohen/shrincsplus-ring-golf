import Uniform2752InteriorBandSieveShortRef

/-! `classify`, `images` and `delete` against the Python on two short sets. -/

namespace Uniform2752InteriorBandSieveShortRefCheck
open Uniform2752InteriorBandSieveShortRef
set_option maxRecDepth 100000

theorem classify0 : firstAge1 [2, 9, 13, 21, 37] = 4 ∧ lastAge1 [2, 9, 13, 21, 37] = 1 ∧ least [2, 9, 13, 21, 37] = 0 ∧ intervals 0 [2, 9, 13, 21, 37] = [] := by decide +kernel
theorem images0 : images [] = [0, 0, 0, 0, 0] := by decide +kernel
theorem delete0 : (deleteRef [2, 9, 13, 21, 37]).getLast? = some ([2, 13, 21, 37], [3], 15) := by decide +kernel
theorem classify1 : firstAge1 [0, 15, 17, 21, 53] = 6 ∧ lastAge1 [0, 15, 17, 21, 53] = 2 ∧ least [0, 15, 17, 21, 53] = 1 ∧ intervals 0 [0, 15, 17, 21, 53] = [(2, 20)] := by decide +kernel
theorem images1 : images [(2, 20)] = [288, 576, 1152, 2049, 2049] := by decide +kernel
theorem delete1 : (deleteRef [0, 15, 17, 21, 53]).getLast? = some ([0, 21, 53], [3, 4], 930) := by decide +kernel

end Uniform2752InteriorBandSieveShortRefCheck
