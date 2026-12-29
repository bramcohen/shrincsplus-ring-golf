import RetainFeeCache2752
import RetainSelected00062752
import RetainTableInputs2752

namespace RetainPacked2752.ColdJoin.First
open RetainBatch2752 PriceCache
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536
def testCharges : List (Request × Nat) := [
  ((0,15,0,6,0,0,0,0,0),0),
  ((0,15,0,6,0,0,0,0,1),0),
  ((0,15,0,6,0,0,0,0,2),0),
  ((0,15,0,6,0,0,0,0,3),0),
  ((0,15,0,6,0,0,0,0,4),0),
  ((0,15,0,6,0,0,0,0,5),195324934019888888336933513444378279742403513027322305184167221168652),
  ((0,15,0,6,0,0,0,0,6),1201354372283458768545498615635992184910129062999525231562368622148688),
  ((0,15,0,6,0,1,0,1,0),0),
  ((0,15,0,6,0,1,0,1,1),0),
  ((0,15,0,6,0,1,0,1,2),0),
  ((0,15,0,6,0,1,0,1,3),0),
  ((0,15,0,6,0,1,0,1,4),0),
  ((0,15,0,6,0,1,0,1,5),4973637244199029057022450965708007713822473092806437408940985460432786662),
  ((0,15,0,6,0,2,0,2,0),0),
  ((0,15,0,6,0,2,0,2,1),0),
  ((0,15,0,6,0,2,0,2,2),0),
  ((0,15,0,6,0,2,0,2,3),0),
  ((0,15,0,6,0,2,0,2,4),0),
  ((0,15,0,6,0,3,0,3,0),0),
  ((0,15,0,6,0,3,0,3,1),0),
  ((0,15,0,6,0,3,0,3,2),0),
  ((0,15,0,6,0,3,0,3,3),0),
  ((0,15,0,6,0,4,0,4,0),0),
  ((0,15,0,6,0,4,0,4,1),0),
  ((0,15,0,6,0,4,0,4,2),0),
  ((0,15,0,6,0,5,0,5,0),0),
  ((0,15,0,6,0,5,0,5,1),0),
  ((0,15,0,6,0,6,0,6,0),0)
]

def coldRows : List (ColdJoin.Key × Nat) := [
  ((0,0,5),36127299796318648786799222646672206621154953769533533566863569227353873920),
  ((0,1,5),919923944687052414386872530617353106748604623245478663157724670761648221003520),
  ((0,0,6),222202504697548533830175423948033114520977471492392186829775700352621332480)
]

theorem firstProfile (h : Valid (rate (priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6))) testCharges) :
    original 16 6 (priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6)) (0,0,0,false,false,0,0) = coldRows := by
  apply check 16 6 _ testCharges h 0 0 0 false false 0 0 _ _ Selection.selected000_0_eq
  decide +kernel

end RetainPacked2752.ColdJoin.First
