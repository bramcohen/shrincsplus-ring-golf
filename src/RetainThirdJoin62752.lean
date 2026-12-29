import RetainSevenBands2752
import RetainThirdData62752
import RetainCondense352752
import RetainCondense362752

namespace RetainPacked2752.Check6
open RetainBatch2752 Products
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def checked2 : Batch Output :=
  (((((targets0 ++ targets1) ++ targets2) ++ targets3) ++ targets4) ++ targets5) ++ targets6

theorem encoded3 : Encodes 16 3 6 checked2 inputs3 :=
  (((((encoded3_0.append encoded3_1).append encoded3_2).append
    encoded3_3).append encoded3_4).append encoded3_5).append encoded3_6

end RetainPacked2752.Check6
