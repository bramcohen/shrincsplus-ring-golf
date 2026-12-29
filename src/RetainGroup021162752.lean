import RetainSelected02162752
import RetainSample00162752
import RetainPricePack1362752
import RetainPricePack1462752
import RetainPricePack1562752
import RetainPricePack1662752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0211 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 45))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 21))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 13))
        quotePanel46
        quotePanel48)
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 29))
        quotePanel50
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 37))
          quotePanel52
          quotePanel54)))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 89))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 53))
        quotePanel56
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 61))
          quotePanel58
          quotePanel60))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 105))
        quotePanel65
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 121))
          quotePanel68
          quotePanel71))))

def profile0211_10 : Batch ColdJoin.Key := [
  ((0,0,1),178242463422140776516984558968891489898016323462930573579055508050694462471273592330326206818421420851200),
  ((0,1,1),6504705939427036407222338464244205091742097229318735443668922272826668180913351887169144057345386086400),
  ((0,0,2),144226688714363492970722550294019931442536016502832675536717706393268071309163204179588309454366814371840)
]

theorem profile0211_10_eq :
    charges 16 priced6 (0,2,1,true,false,1,0) = profile0211_10 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 1 0 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_20 : Batch ColdJoin.Key := [
  ((0,0,0),356484926844281553033969117937782979796032646925861147158111016101388924942547184660652413636842841702400),
  ((0,1,0),13009411878854072814444676928488410183484194458637470887337844545653336361826703774338288114690772172800),
  ((0,0,1),559021511669092975527468152441225585008524236555973195200069908422142503194906170243273685908776403599360)
]

theorem profile0211_20_eq :
    charges 16 priced6 (0,2,1,true,false,2,0) = profile0211_20 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 2 0 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_21 : Batch ColdJoin.Key := [
  ((0,0,0),712969853688563106067938235875565959592065293851722294316222032202777849885094369321304827273685683404800),
  ((0,1,0),26018823757708145628889353856976820366968388917274941774675689091306672723653407548676576229381544345600),
  ((0,0,1),853970797950983305800239108270294163376266959658433419344252605907371835831011491890431130307199822725120)
]

theorem profile0211_21_eq :
    charges 16 priced6 (0,2,1,true,false,2,1) = profile0211_21 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 2 1 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_30 : Batch ColdJoin.Key := [
  ((0,0,0),1659179291818917930226982408588822614263952880212562078653408808115497727542971864254741505817638356910080)
]

theorem profile0211_30_eq :
    charges 16 priced6 (0,2,1,true,false,3,0) = profile0211_30 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 3 0 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_31 : Batch ColdJoin.Key := [
  ((0,0,0),2790214132863430569944570423953331215246342733518098215195043194357169113968342031317250528614570744872960)
]

theorem profile0211_31_eq :
    charges 16 priced6 (0,2,1,true,false,3,1) = profile0211_31 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 3 1 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_32 : Batch ColdJoin.Key := [
  ((0,0,0),8096205875218342192451816483466795896509008842419718773174975203737080750672522589897326618334062874460160)
]

theorem profile0211_32_eq :
    charges 16 priced6 (0,2,1,true,false,3,2) = profile0211_32 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 3 2 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

def profile0211_33 : Batch ColdJoin.Key := [
  ((0,0,0),5104391839157981677244697028182025974817630475023911270811036445616193057571464689333128275208443375124480)
]

theorem profile0211_33_eq :
    charges 16 priced6 (0,2,1,true,false,3,3) = profile0211_33 := by
  refine Rates.quoted fees0211 16 0 2 1 true false 3 3 _ _
    Selection.selected021_1_eq ?_
  decide +kernel

noncomputable def group0211 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0211_10_eq
  let b := put b _ _ profile0211_20_eq
  let b := put b _ _ profile0211_21_eq
  let b := put b _ _ profile0211_30_eq
  let b := put b _ _ profile0211_31_eq
  let b := put b _ _ profile0211_32_eq
  let b := put b _ _ profile0211_33_eq
  b

end RetainPacked2752.ColdClip.Input6
