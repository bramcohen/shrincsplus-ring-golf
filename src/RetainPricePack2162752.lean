import RetainSample00162752
import RetainMinimum1062752
import RetainMinimum1162752
import RetainQuotes6062752
import RetainQuotes6162752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

def points122 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel122 (tar : Tariff)
    (h0 : tar 2 6 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 6 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 2 6 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 2 6 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 2 6 1 2) points122 := by
  unfold points122
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel122 : Rates priced6 := by
  refine Rates.panel 2 6 1 2 2 ?_ points122 (collectPanel122 _
    price122_0 price122_1 price122_2 price122_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum122

def points123 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
]

private theorem collectPanel123 (tar : Tariff)
    (h0 : tar 2 6 2 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 6 2 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    : PriceCache.Valid (Rates.price tar 2 6 2 2) points123 := by
  unfold points123
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  rfl

noncomputable def quotePanel123 : Rates priced6 := by
  refine Rates.panel 2 6 2 2 2 ?_ points123 (collectPanel123 _
    price123_0 price123_1)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum123

def points124 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
]

private theorem collectPanel124 (tar : Tariff)
    (h0 : tar 2 7 2 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 2 7 2 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 2 7 2 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    : PriceCache.Valid (Rates.price tar 2 7 2 2) points124 := by
  unfold points124
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  rfl

noncomputable def quotePanel124 : Rates priced6 := by
  refine Rates.panel 2 7 2 2 2 ?_ points124 (collectPanel124 _
    price124_0 price124_1 price124_2)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum124

noncomputable def quotePanel125 : Rates priced6 := by
  refine Rates.panel 2 12 0 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum125

noncomputable def quotePanel126 : Rates priced6 := by
  refine Rates.panel 2 12 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum126

noncomputable def quotePanel127 : Rates priced6 := by
  refine Rates.panel 2 13 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum127

noncomputable def quotePanel128 : Rates priced6 := by
  refine Rates.panel 2 13 2 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum128

noncomputable def quotePanel129 : Rates priced6 := by
  refine Rates.panel 2 14 1 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum129

noncomputable def quotePanel130 : Rates priced6 := by
  refine Rates.panel 2 14 2 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum130

noncomputable def quotePanel131 : Rates priced6 := by
  refine Rates.panel 2 15 2 2 3 ?_ [] (by rfl)
  intro s p y h D hD
  exact Low.price_zero 6 3 _ _ _ _ _ _ _ _ _ _ _ hD minimum131

def points132 : Batch Rates.Point := [
  ((0,0,0,4,2),0),
  ((1,0,0,4,2),15008865834368839868530795958556903394827017259461451863409102149552630610593183839456),
  ((2,0,0,4,2),1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302),
  ((3,0,0,4,2),6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143),
  ((4,0,0,4,2),15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
]

private theorem collectPanel132 (tar : Tariff)
    (h0 : tar 3 8 0 2 0 0 0 4 2 = 0)
    (h1 : tar 3 8 0 2 1 0 0 4 2 = 15008865834368839868530795958556903394827017259461451863409102149552630610593183839456)
    (h2 : tar 3 8 0 2 2 0 0 4 2 = 1342607804349466496730500933099571968724133732802419969561963908244768563616292965186302)
    (h3 : tar 3 8 0 2 3 0 0 4 2 = 6212527185966035132209235276257015023524306407796379346334473543841913835207162715324143)
    (h4 : tar 3 8 0 2 4 0 0 4 2 = 15128599986632486390364367733374405106762400127589650162039120286555976591538878039274153)
    : PriceCache.Valid (Rates.price tar 3 8 0 2) points132 := by
  unfold points132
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

noncomputable def quotePanel132 : Rates priced6 := by
  refine Rates.panel 3 8 0 2 2 ?_ points132 (collectPanel132 _
    price132_0 price132_1 price132_2 price132_3 price132_4)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum132

def points133 : Batch Rates.Point := [
  ((0,0,0,4,2),56136275988253641854385768757081803196375696208735404680031052880064603917),
  ((1,0,0,4,2),15636607483877697337362172863201546278546490833021167813952097191946733655356011450313),
  ((2,0,0,4,2),1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987),
  ((3,0,0,4,2),6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
]

private theorem collectPanel133 (tar : Tariff)
    (h0 : tar 3 8 1 2 0 0 0 4 2 = 56136275988253641854385768757081803196375696208735404680031052880064603917)
    (h1 : tar 3 8 1 2 1 0 0 4 2 = 15636607483877697337362172863201546278546490833021167813952097191946733655356011450313)
    (h2 : tar 3 8 1 2 2 0 0 4 2 = 1344494517973864201780970788521810327235389271859649491252875420848585061632028338395987)
    (h3 : tar 3 8 1 2 3 0 0 4 2 = 6214138474394461273226568667964667423352364443122747546479315814837706376886631479682428)
    : PriceCache.Valid (Rates.price tar 3 8 1 2) points133 := by
  unfold points133
  refine ColdJoin.First.prepend ?_ ?_
  · exact h0
  refine ColdJoin.First.prepend ?_ ?_
  · exact h1
  refine ColdJoin.First.prepend ?_ ?_
  · exact h2
  refine ColdJoin.First.prepend ?_ ?_
  · exact h3
  rfl

noncomputable def quotePanel133 : Rates priced6 := by
  refine Rates.panel 3 8 1 2 2 ?_ points133 (collectPanel133 _
    price133_0 price133_1 price133_2 price133_3)
  intro s p y h D hD
  exact Low.price_zero 6 2 _ _ _ _ _ _ _ _ _ _ _ hD minimum133

end RetainPacked2752.ColdClip.Input6
