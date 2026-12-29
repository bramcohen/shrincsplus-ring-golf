import RetainSelected03162752
import RetainSample00162752
import RetainPricePack1862752
import RetainPricePack1962752
import RetainPricePack2062752
import RetainPricePack2162752
import RetainPricePack2262752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0310 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 44))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 20))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 12))
          quotePanel86
          quotePanel88)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 28))
          quotePanel90
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 36))
            quotePanel92
            quotePanel94)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 72))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 52))
          quotePanel96
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 60))
            quotePanel98
            quotePanel100))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 77))
          quotePanel102
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 88))
            quotePanel104
            quotePanel106))))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 144))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 104))
          quotePanel108
          quotePanel110)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 120))
          quotePanel112
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 125))
            quotePanel114
            quotePanel116)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
          quotePanel118
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 176))
            quotePanel120
            quotePanel125))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 224))
          quotePanel127
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
            quotePanel132
            quotePanel134)))))

def profile0310_10 : Batch ColdJoin.Key := [
  ((0,0,1),5430953607542283006035562903904616240633581263010755933462823127104537391270824271954425859885837103316111589376),
  ((2,0,1),2754416285216874611347404971477558106801044686134193959855347322604803865933772816825421501895932834278513049600)
]

theorem profile0310_10_eq :
    charges 16 priced6 (0,3,1,false,false,1,0) = profile0310_10 := by
  refine Rates.quoted fees0310 16 0 3 1 false false 1 0 _ _
    Selection.selected031_0_eq ?_
  decide +kernel

def profile0310_20 : Batch ColdJoin.Key := [
  ((0,0,0),10861907215084566012071125807809232481267162526021511866925646254209074782541648543908851719771674206632223178752),
  ((2,0,0),5508832570433749222694809942955116213602089372268387919710694645209607731867545633650843003791865668557026099200)
]

theorem profile0310_20_eq :
    charges 16 priced6 (0,3,1,false,false,2,0) = profile0310_20 := by
  refine Rates.quoted fees0310 16 0 3 1 false false 2 0 _ _
    Selection.selected031_0_eq ?_
  decide +kernel

def profile0310_21 : Batch ColdJoin.Key := [
  ((0,0,0),21723814430169132024142251615618464962534325052043023733851292508418149565083297087817703439543348413264446357504),
  ((2,0,0),11017665140867498445389619885910232427204178744536775839421389290419215463735091267301686007583731337114052198400)
]

theorem profile0310_21_eq :
    charges 16 priced6 (0,3,1,false,false,2,1) = profile0310_21 := by
  refine Rates.quoted fees0310 16 0 3 1 false false 2 1 _ _
    Selection.selected031_0_eq ?_
  decide +kernel

noncomputable def group0310 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0310_10_eq
  let b := put b _ _ profile0310_20_eq
  let b := put b _ _ profile0310_21_eq
  b

end RetainPacked2752.ColdClip.Input6
