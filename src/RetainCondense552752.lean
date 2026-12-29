import RetainFifthData62752
import RetainFourthBand562752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem block5_5_0_ok : Encodes 16 5 6 targets4_5 block5_5_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

theorem encoded5_5 : Encodes 16 5 6 targets4_5 reduced5_5 :=
  block5_5_0_ok

end RetainPacked2752.Check6
