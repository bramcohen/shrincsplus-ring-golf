import RetainPriceCache2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open RetainPacked2752.PriceCache
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

def sampleFront1 : List (RetainPacked2752.PriceCache.Front × Nat) := [
  ((0,1,1,4,false,0,0),0),
  ((0,1,1,4,false,1,0),0),
  ((0,1,1,4,false,1,1),0),
  ((0,1,1,4,false,2,0),106385472126087367374143488),
  ((0,1,1,4,false,2,1),528905046081400263933952),
  ((0,1,1,4,false,2,2),664082786653543858176),
  ((0,1,1,4,false,3,0),3572964852669853866365433378033566220288),
  ((0,1,1,4,false,3,1),31984548648574538191747857387995791360),
  ((0,1,1,4,false,3,2),94759417668260604220681558008266752),
  ((0,1,1,4,false,3,3),92538493816660746309259333992448)
]

theorem sampleFront1_eq : RetainPacked2752.PriceCache.Valid (RetainPacked2752.PriceCache.readFront (tables 6)) sampleFront1 := by
  unfold RetainPacked2752.PriceCache.Valid
  decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
