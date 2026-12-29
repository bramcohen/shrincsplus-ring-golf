import RetainSixthData62752
import RetainFifthBand662752

namespace RetainPacked2752.Check6
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem block6_6_0_ok : Encodes 16 6 6 targets5_6 block6_6_0 := by
  apply Encodes.check
  · decide +kernel
  · decide +kernel

theorem encoded6_6 : Encodes 16 6 6 targets5_6 reduced6_6 :=
  block6_6_0_ok

end RetainPacked2752.Check6
