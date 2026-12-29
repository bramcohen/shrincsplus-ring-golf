import RetainSample00162752
import RetainMinimum0362752
import RetainMinimum0462752
import RetainQuotes4662752
import RetainQuotes4762752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

def points47 : Batch Rates.Point := [
  ((0,0,0,3,3),655997935803609072763690772722494260671128026939677340223909970358992886),
  ((1,0,0,3,3),19822969734386550868185807866105674532257124347698841893047002052210690919256210538),
  ((2,0,0,3,3),1623157214066957021297579317595293136573532513602073528394556635560841357900320308532),
  ((3,0,0,3,3),7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
]

private theorem collectPanel47 (tar : Tariff)
    (h0 : tar 0 3 0 3 0 0 0 3 3 = 655997935803609072763690772722494260671128026939677340223909970358992886)
    (h1 : tar 0 3 0 3 1 0 0 3 3 = 19822969734386550868185807866105674532257124347698841893047002052210690919256210538)
    (h2 : tar 0 3 0 3 2 0 0 3 3 = 1623157214066957021297579317595293136573532513602073528394556635560841357900320308532)
    (h3 : tar 0 3 0 3 3 0 0 3 3 = 7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
    : PriceCache.Valid (Rates.price tar 0 3 0 3) points47 := by
  unfold points47
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel47 : Rates priced6 := by
  refine Rates.panel 0 3 0 3 3 ?_ points47 (collectPanel47 _
    price47_0 price47_1 price47_2 price47_3)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum47

def points48 : Batch Rates.Point := [
  ((0,0,0,3,3),7729412505296578199651521851473999471660601875183881916235707027109460515),
  ((1,0,0,3,3),20333041133528310088888887889619036387225903292436289069660564773494303811482327673),
  ((2,0,0,3,3),1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
]

private theorem collectPanel48 (tar : Tariff)
    (h0 : tar 0 3 1 3 0 0 0 3 3 = 7729412505296578199651521851473999471660601875183881916235707027109460515)
    (h1 : tar 0 3 1 3 1 0 0 3 3 = 20333041133528310088888887889619036387225903292436289069660564773494303811482327673)
    (h2 : tar 0 3 1 3 2 0 0 3 3 = 1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
    : PriceCache.Valid (Rates.price tar 0 3 1 3) points48 := by
  unfold points48
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel48 : Rates priced6 := by
  refine Rates.panel 0 3 1 3 3 ?_ points48 (collectPanel48 _
    price48_0 price48_1 price48_2)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum48

def points49 : Batch Rates.Point := [
  ((0,0,0,3,3),655997935803609072763690772722494260671128026939677340223909970358992886),
  ((1,0,0,3,3),19822969734386550868185807866105674532257124347698841893047002052210690919256210538),
  ((2,0,0,3,3),1623157214066957021297579317595293136573532513602073528394556635560841357900320308532),
  ((3,0,0,3,3),7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
]

private theorem collectPanel49 (tar : Tariff)
    (h0 : tar 0 5 0 3 0 0 0 3 3 = 655997935803609072763690772722494260671128026939677340223909970358992886)
    (h1 : tar 0 5 0 3 1 0 0 3 3 = 19822969734386550868185807866105674532257124347698841893047002052210690919256210538)
    (h2 : tar 0 5 0 3 2 0 0 3 3 = 1623157214066957021297579317595293136573532513602073528394556635560841357900320308532)
    (h3 : tar 0 5 0 3 3 0 0 3 3 = 7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
    : PriceCache.Valid (Rates.price tar 0 5 0 3) points49 := by
  unfold points49
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel49 : Rates priced6 := by
  refine Rates.panel 0 5 0 3 3 ?_ points49 (collectPanel49 _
    price49_0 price49_1 price49_2 price49_3)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum49

def points50 : Batch Rates.Point := [
  ((0,0,0,3,3),7729412505296578199651521851473999471660601875183881916235707027109460515),
  ((1,0,0,3,3),20333041133528310088888887889619036387225903292436289069660564773494303811482327673),
  ((2,0,0,3,3),1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
]

private theorem collectPanel50 (tar : Tariff)
    (h0 : tar 0 5 1 3 0 0 0 3 3 = 7729412505296578199651521851473999471660601875183881916235707027109460515)
    (h1 : tar 0 5 1 3 1 0 0 3 3 = 20333041133528310088888887889619036387225903292436289069660564773494303811482327673)
    (h2 : tar 0 5 1 3 2 0 0 3 3 = 1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
    : PriceCache.Valid (Rates.price tar 0 5 1 3) points50 := by
  unfold points50
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel50 : Rates priced6 := by
  refine Rates.panel 0 5 1 3 3 ?_ points50 (collectPanel50 _
    price50_0 price50_1 price50_2)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum50

noncomputable def quotePanel51 : Rates priced6 := by
  refine Rates.panel 0 7 0 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum51

noncomputable def quotePanel52 : Rates priced6 := by
  refine Rates.panel 0 7 1 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum52

def points53 : Batch Rates.Point := [
  ((0,0,0,3,3),655997935803609072763690772722494260671128026939677340223909970358992886),
  ((1,0,0,3,3),19822969734386550868185807866105674532257124347698841893047002052210690919256210538),
  ((2,0,0,3,3),1623157214066957021297579317595293136573532513602073528394556635560841357900320308532),
  ((3,0,0,3,3),7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
]

private theorem collectPanel53 (tar : Tariff)
    (h0 : tar 0 9 0 3 0 0 0 3 3 = 655997935803609072763690772722494260671128026939677340223909970358992886)
    (h1 : tar 0 9 0 3 1 0 0 3 3 = 19822969734386550868185807866105674532257124347698841893047002052210690919256210538)
    (h2 : tar 0 9 0 3 2 0 0 3 3 = 1623157214066957021297579317595293136573532513602073528394556635560841357900320308532)
    (h3 : tar 0 9 0 3 3 0 0 3 3 = 7620446791088913289741113505645613488797195500851287070616863754322180604671237873503)
    : PriceCache.Valid (Rates.price tar 0 9 0 3) points53 := by
  unfold points53
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel53 : Rates priced6 := by
  refine Rates.panel 0 9 0 3 3 ?_ points53 (collectPanel53 _
    price53_0 price53_1 price53_2 price53_3)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum53

def points54 : Batch Rates.Point := [
  ((0,0,0,3,3),7729412505296578199651521851473999471660601875183881916235707027109460515),
  ((1,0,0,3,3),20333041133528310088888887889619036387225903292436289069660564773494303811482327673),
  ((2,0,0,3,3),1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
]

private theorem collectPanel54 (tar : Tariff)
    (h0 : tar 0 9 1 3 0 0 0 3 3 = 7729412505296578199651521851473999471660601875183881916235707027109460515)
    (h1 : tar 0 9 1 3 1 0 0 3 3 = 20333041133528310088888887889619036387225903292436289069660564773494303811482327673)
    (h2 : tar 0 9 1 3 2 0 0 3 3 = 1624333369617200514657155872653436060929878088867174732315278588396871008523114204646)
    : PriceCache.Valid (Rates.price tar 0 9 1 3) points54 := by
  unfold points54
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel54 : Rates priced6 := by
  refine Rates.panel 0 9 1 3 3 ?_ points54 (collectPanel54 _
    price54_0 price54_1 price54_2)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum54

noncomputable def quotePanel55 : Rates priced6 := by
  refine Rates.panel 0 11 0 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum55

noncomputable def quotePanel56 : Rates priced6 := by
  refine Rates.panel 0 11 1 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum56

noncomputable def quotePanel57 : Rates priced6 := by
  refine Rates.panel 0 13 0 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum57

noncomputable def quotePanel58 : Rates priced6 := by
  refine Rates.panel 0 13 1 3 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum58

end RetainPacked2752.ColdClip.Input6
