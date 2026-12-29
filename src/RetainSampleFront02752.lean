import RetainPriceCache2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open RetainPacked2752.PriceCache
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

def sampleFront0 : List (RetainPacked2752.PriceCache.Front × Nat) := [
  ((0,1,0,6,false,0,0),0),
  ((0,1,0,6,false,1,0),0),
  ((0,1,0,6,false,1,1),0),
  ((0,1,0,6,false,2,0),106385472126087367374143488),
  ((0,1,0,6,false,2,1),528905046081400263933952),
  ((0,1,0,6,false,2,2),664082786653543858176),
  ((0,1,0,6,false,3,0),3572964852669853866365433378033566220288),
  ((0,1,0,6,false,3,1),31984548648574538191747857387995791360),
  ((0,1,0,6,false,3,2),94759417668260604220681558008266752),
  ((0,1,0,6,false,3,3),92538493816660746309259333992448),
  ((0,1,0,6,false,4,0),251066494604951375975150338462887872336856196705157120),
  ((0,1,0,6,false,4,1),3216156144749762780083725448128240475007380866727936),
  ((0,1,0,6,false,4,2),15390011870448365397451497608573906055628578619392),
  ((0,1,0,6,false,4,3),32544220826389022704547791532551508891088715776),
  ((0,1,0,6,false,4,4),25581974635293592431891885153910425113001984)
]

theorem sampleFront0_eq : RetainPacked2752.PriceCache.Valid (RetainPacked2752.PriceCache.readFront (tables 6)) sampleFront0 := by
  unfold RetainPacked2752.PriceCache.Valid
  decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
