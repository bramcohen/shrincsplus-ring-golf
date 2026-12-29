import RetainSample00162752
import RetainMinimum0862752
import RetainMinimum0962752
import RetainQuotes5862752
import RetainQuotes5962752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def quotePanel98 : Rates priced6 := by
  refine Rates.panel 0 13 0 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum98

noncomputable def quotePanel99 : Rates priced6 := by
  refine Rates.panel 0 13 1 2 4 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 4 _ _ _ _ _ _ _ _ _ _ _ hD minimum99

noncomputable def quotePanel100 : Rates priced6 := by
  refine Rates.panel 0 15 0 2 5 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 5 _ _ _ _ _ _ _ _ _ _ _ hD minimum100

noncomputable def quotePanel101 : Rates priced6 := by
  refine Rates.panel 0 15 1 2 5 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 5 _ _ _ _ _ _ _ _ _ _ _ hD minimum101

def points102 : Batch Rates.Point := [
  ((0,0,0,4,2),0),
  ((1,0,0,4,2),15008865834368839868530795958556903394827017259461451863409102149552630610593183839456),
  ((2,0,0,4,2),1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302),
  ((3,0,0,4,2),6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143),
  ((4,0,0,4,2),15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
]

private theorem collectPanel102 (tar : Tariff)
    (h0 : tar 1 2 0 2 0 0 0 4 2 = 0)
    (h1 : tar 1 2 0 2 1 0 0 4 2 = 15008865834368839868530795958556903394827017259461451863409102149552630610593183839456)
    (h2 : tar 1 2 0 2 2 0 0 4 2 = 1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302)
    (h3 : tar 1 2 0 2 3 0 0 4 2 = 6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143)
    (h4 : tar 1 2 0 2 4 0 0 4 2 = 15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
    : PriceCache.Valid (Rates.price tar 1 2 0 2) points102 := by
  unfold points102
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

noncomputable def quotePanel102 : Rates priced6 := by
  refine Rates.panel 1 2 0 2 2 ?_ points102 (collectPanel102 _
    price102_0 price102_1 price102_2 price102_3 price102_4)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum102

def points103 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel103 (tar : Tariff)
    (h0 : tar 1 2 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 1 2 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 1 2 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 1 2 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 1 2 1 2) points103 := by
  unfold points103
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel103 : Rates priced6 := by
  refine Rates.panel 1 2 1 2 2 ?_ points103 (collectPanel103 _
    price103_0 price103_1 price103_2 price103_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum103

def points104 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel104 (tar : Tariff)
    (h0 : tar 1 3 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 1 3 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 1 3 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 1 3 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 1 3 1 2) points104 := by
  unfold points104
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel104 : Rates priced6 := by
  refine Rates.panel 1 3 1 2 2 ?_ points104 (collectPanel104 _
    price104_0 price104_1 price104_2 price104_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum104

def points105 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
]

private theorem collectPanel105 (tar : Tariff)
    (h0 : tar 1 3 2 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 1 3 2 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 1 3 2 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    : PriceCache.Valid (Rates.price tar 1 3 2 2) points105 := by
  unfold points105
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel105 : Rates priced6 := by
  refine Rates.panel 1 3 2 2 2 ?_ points105 (collectPanel105 _
    price105_0 price105_1 price105_2)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum105

noncomputable def quotePanel106 : Rates priced6 := by
  refine Rates.panel 1 6 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum106

noncomputable def quotePanel107 : Rates priced6 := by
  refine Rates.panel 1 6 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum107

noncomputable def quotePanel108 : Rates priced6 := by
  refine Rates.panel 1 7 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum108

noncomputable def quotePanel109 : Rates priced6 := by
  refine Rates.panel 1 7 2 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum109

end RetainPacked2752.ColdClip.Input6
