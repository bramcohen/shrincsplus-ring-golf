import RetainFirstInputs62752
import RetainFirstCharges62752

namespace RetainPacked2752.ColdJoin.First
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

theorem firstMin (big : Bool) :
    Low.Vanishes 5 ((tables 6).front 0 15 0 6 big) := by
  have h : ∀ (g : Bool) (a j : Fin 5), j.val ≤ a.val →
      (tables 6).front 0 15 0 6 g a.val j.val = 0 := by decide +kernel
  intro a j ha hj
  exact h big ⟨a,ha⟩ ⟨j,by omega⟩ hj

private theorem patch_first :
    PriceCache.patch (tables 6) front15 firstRear firstRank = tables 6 :=
  PriceCache.patch_eq _ _ _ _ front15_eq firstRear_eq firstRank_eq

theorem v05 :
    priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 15 0 6 0 0 0 0 5 = 195324934019888888336933513444378279742403513027322305184167221168652 := by
  rw [← patch_first]
  decide +kernel

theorem v06 :
    priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 15 0 6 0 0 0 0 6 = 1201354372283458768545498615635992184910129062999525231562368622148688 := by
  rw [← patch_first]
  decide +kernel

theorem v15 :
    priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 15 0 6 0 1 0 1 5 = 4973637244199029057022450965708007713822473092806437408940985460432786662 := by
  rw [← patch_first]
  decide +kernel

theorem allCharges :
    PriceCache.Valid (rate (priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6)))
      testCharges := by
  refine verified _ ?_ v05 v06 v15
  intro p D h
  exact Low.price_zero 6 5 _ _ _ _ _ _ _ _ _ _ _ h firstMin

theorem firstValue :
    original 16 6 (priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6))
      (0,0,0,false,false,0,0) = coldRows :=
  firstProfile allCharges

end RetainPacked2752.ColdJoin.First
