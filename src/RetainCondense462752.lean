import RetainFourthData62752
import RetainThirdBand662752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem block4_6_0_ok : Encodes 16 4 6 targets3_6 block4_6_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

theorem encoded4_6 : Encodes 16 4 6 targets3_6 reduced4_6 :=
  block4_6_0_ok

end RetainPacked2752.Check6
