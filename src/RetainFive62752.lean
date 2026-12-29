import RetainExtraRank62752
import RetainColdProfiles62752

namespace RetainPacked2752.ColdJoin.First
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752
def five : Batch Request := [
  ((0,15,0,6,0,0,0,0,5),195324934019888888336933513444378279742403513027322305184167221168652),
  ((0,15,0,6,0,0,0,0,6),1201354372283458768545498615635992184910129062999525231562368622148688),
  ((0,15,0,6,0,1,0,1,5),4973637244199029057022450965708007713822473092806437408940985460432786662),
  ((0,15,0,6,0,0,0,1,5),483200638028339308312426013179032699308762484792657537683557865505436),
  ((0,15,0,6,0,1,1,1,5),6642744219632787795579841050995919047659293571543927589423100190400975)
]

def supply (fee : Tariff) : Tariff :=
  fun d m r b s p y h D =>
    if d=0 ∧ m=15 ∧ r=0 ∧ b=6 ∧ D<5 then 0
    else tariff fee five d m r b s p y h D

theorem supply_eq (fee : Tariff)
    (low : ∀ s p y h D, D < 5 → fee 0 15 0 6 s p y h D = 0)
    (h0 : fee 0 15 0 6 0 0 0 0 5 = 195324934019888888336933513444378279742403513027322305184167221168652)
    (h1 : fee 0 15 0 6 0 0 0 0 6 = 1201354372283458768545498615635992184910129062999525231562368622148688)
    (h2 : fee 0 15 0 6 0 1 0 1 5 = 4973637244199029057022450965708007713822473092806437408940985460432786662)
    (h3 : fee 0 15 0 6 0 0 0 1 5 = 483200638028339308312426013179032699308762484792657537683557865505436)
    (h4 : fee 0 15 0 6 0 1 1 1 5 = 6642744219632787795579841050995919047659293571543927589423100190400975)
    : supply fee = fee := by
  have ok : PriceCache.Valid (rate fee) five := by
    unfold five
    refine prepend ?_ ?_
    · exact h0
    refine prepend ?_ ?_
    · exact h1
    refine prepend ?_ ?_
    · exact h2
    refine prepend ?_ ?_
    · exact h3
    refine prepend ?_ ?_
    · exact h4
    rfl
  funext d m r b s p y h D
  rw [supply, tariff_eq fee five ok]
  split
  · rename_i step
    rcases step with ⟨rfl, rfl, rfl, rfl, hD⟩
    exact (low s p y h D hD).symm
  · rfl

noncomputable def fullFee := priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6)

theorem supply_full : supply fullFee = fullFee := by
  refine supply_eq _ ?_ v05 v06 v15 extra3 extra4
  intro s p y h D hD
  exact Low.price_zero 6 5 _ _ _ _ _ _ _ _ _ _ _ hD firstMin

end RetainPacked2752.ColdJoin.First
