import RetainSample00162752
import RetainMinimum0962752
import RetainMinimum1062752
import RetainQuotes5962752
import RetainQuotes6062752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def quotePanel110 : Rates priced6 := by
  refine Rates.panel 1 10 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum110

noncomputable def quotePanel111 : Rates priced6 := by
  refine Rates.panel 1 10 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum111

noncomputable def quotePanel112 : Rates priced6 := by
  refine Rates.panel 1 11 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum112

noncomputable def quotePanel113 : Rates priced6 := by
  refine Rates.panel 1 11 2 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum113

noncomputable def quotePanel114 : Rates priced6 := by
  refine Rates.panel 1 14 0 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum114

noncomputable def quotePanel115 : Rates priced6 := by
  refine Rates.panel 1 14 1 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum115

noncomputable def quotePanel116 : Rates priced6 := by
  refine Rates.panel 1 15 1 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum116

noncomputable def quotePanel117 : Rates priced6 := by
  refine Rates.panel 1 15 2 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum117

def points118 : Batch Rates.Point := [
  ((0,0,0,4,2),0),
  ((1,0,0,4,2),15008865834368839868530795958556903394827017259461451863409102149552630610593183839456),
  ((2,0,0,4,2),1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302),
  ((3,0,0,4,2),6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143),
  ((4,0,0,4,2),15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
]

private theorem collectPanel118 (tar : Tariff)
    (h0 : tar 2 4 0 2 0 0 0 4 2 = 0)
    (h1 : tar 2 4 0 2 1 0 0 4 2 = 15008865834368839868530795958556903394827017259461451863409102149552630610593183839456)
    (h2 : tar 2 4 0 2 2 0 0 4 2 = 1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302)
    (h3 : tar 2 4 0 2 3 0 0 4 2 = 6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143)
    (h4 : tar 2 4 0 2 4 0 0 4 2 = 15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
    : PriceCache.Valid (Rates.price tar 2 4 0 2) points118 := by
  unfold points118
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

noncomputable def quotePanel118 : Rates priced6 := by
  refine Rates.panel 2 4 0 2 2 ?_ points118 (collectPanel118 _
    price118_0 price118_1 price118_2 price118_3 price118_4)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum118

def points119 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel119 (tar : Tariff)
    (h0 : tar 2 4 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 4 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 2 4 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 2 4 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 2 4 1 2) points119 := by
  unfold points119
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel119 : Rates priced6 := by
  refine Rates.panel 2 4 1 2 2 ?_ points119 (collectPanel119 _
    price119_0 price119_1 price119_2 price119_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum119

def points120 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel120 (tar : Tariff)
    (h0 : tar 2 5 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 5 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 2 5 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 2 5 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 2 5 1 2) points120 := by
  unfold points120
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel120 : Rates priced6 := by
  refine Rates.panel 2 5 1 2 2 ?_ points120 (collectPanel120 _
    price120_0 price120_1 price120_2 price120_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum120

def points121 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
]

private theorem collectPanel121 (tar : Tariff)
    (h0 : tar 2 5 2 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 5 2 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 2 5 2 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    : PriceCache.Valid (Rates.price tar 2 5 2 2) points121 := by
  unfold points121
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel121 : Rates priced6 := by
  refine Rates.panel 2 5 2 2 2 ?_ points121 (collectPanel121 _
    price121_0 price121_1 price121_2)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum121

end RetainPacked2752.ColdClip.Input6
