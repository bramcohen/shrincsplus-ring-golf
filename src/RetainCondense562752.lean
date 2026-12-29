import RetainFifthData62752
import RetainFourthBand662752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem block5_6_0_ok : Encodes 16 5 6 targets4_6 block5_6_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

theorem encoded5_6 : Encodes 16 5 6 targets4_6 reduced5_6 :=
  block5_6_0_ok

end RetainPacked2752.Check6
