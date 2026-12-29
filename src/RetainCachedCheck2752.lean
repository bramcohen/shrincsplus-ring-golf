import RetainCached2752
import RetainFastCheck2752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000
def portion6 := b6.filter fun x => decide (x.1.k + x.1.n ≤ 1)
def emitted6 := render (cachedVec 16 1 6) portion6
def pop6 := sweep stateIndex 27 (stageUnit 16 6 1) emitted6
theorem firstSlice : pop6.length = 12 ∧
    value (fun _ => 1) pop6 = 307755499472067425264201351219209764002538136721804455 ∧
    value (fun _ => 1) emitted6 = 2492437019609436667154655840586281541395703076370590022870703832271210888802473351210536820906393600000000000 := by
  decide +kernel
end RetainPacked2752.Check6
