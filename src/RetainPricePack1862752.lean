import RetainSample00162752
import RetainMinimum0762752
import RetainMinimum0862752
import RetainQuotes5862752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

def points86 : Batch Rates.Point := [
  ((0,0,0,4,2),0),
  ((1,0,0,4,2),15008865834368839868530795958556903394827017259461451863409102149552630610593183839456),
  ((2,0,0,4,2),1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302),
  ((3,0,0,4,2),6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143),
  ((4,0,0,4,2),15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
]

private theorem collectPanel86 (tar : Tariff)
    (h0 : tar 0 1 0 2 0 0 0 4 2 = 0)
    (h1 : tar 0 1 0 2 1 0 0 4 2 = 15008865834368839868530795958556903394827017259461451863409102149552630610593183839456)
    (h2 : tar 0 1 0 2 2 0 0 4 2 = 1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302)
    (h3 : tar 0 1 0 2 3 0 0 4 2 = 6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143)
    (h4 : tar 0 1 0 2 4 0 0 4 2 = 15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
    : PriceCache.Valid (Rates.price tar 0 1 0 2) points86 := by
  unfold points86
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  refine ColdJoin.First.prepend ?_ ?_
  · exact h4
  rfl

noncomputable def quotePanel86 : Rates priced6 := by
  refine Rates.panel 0 1 0 2 2 ?_ points86 (collectPanel86 _
    price86_0 price86_1 price86_2 price86_3 price86_4)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum86

def points87 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel87 (tar : Tariff)
    (h0 : tar 0 1 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 0 1 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 0 1 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 0 1 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 0 1 1 2) points87 := by
  unfold points87
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel87 : Rates priced6 := by
  refine Rates.panel 0 1 1 2 2 ?_ points87 (collectPanel87 _
    price87_0 price87_1 price87_2 price87_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum87

noncomputable def quotePanel88 : Rates priced6 := by
  refine Rates.panel 0 3 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum88

noncomputable def quotePanel89 : Rates priced6 := by
  refine Rates.panel 0 3 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum89

noncomputable def quotePanel90 : Rates priced6 := by
  refine Rates.panel 0 5 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum90

noncomputable def quotePanel91 : Rates priced6 := by
  refine Rates.panel 0 5 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum91

noncomputable def quotePanel92 : Rates priced6 := by
  refine Rates.panel 0 7 0 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum92

noncomputable def quotePanel93 : Rates priced6 := by
  refine Rates.panel 0 7 1 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum93

noncomputable def quotePanel94 : Rates priced6 := by
  refine Rates.panel 0 9 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum94

noncomputable def quotePanel95 : Rates priced6 := by
  refine Rates.panel 0 9 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum95

noncomputable def quotePanel96 : Rates priced6 := by
  refine Rates.panel 0 11 0 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum96

noncomputable def quotePanel97 : Rates priced6 := by
  refine Rates.panel 0 11 1 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum97

end RetainPacked2752.ColdClip.Input6
