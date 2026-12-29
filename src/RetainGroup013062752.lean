import RetainSelected01362752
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

noncomputable def fees0130 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 60))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 28))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 12))
        quotePanel86
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 20))
          quotePanel88
          quotePanel90))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 44))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 36))
          quotePanel92
          quotePanel94)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 52))
          quotePanel96
          quotePanel98)))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 120))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 88))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 72))
          quotePanel100
          quotePanel102)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 104))
          quotePanel106
          quotePanel110))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 153))
          quotePanel114
          quotePanel122)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
          quotePanel129
          quotePanel136))))

def profile0130_10 : Batch ColdJoin.Key := [
  ((0,0,1),4114071099992900652126468227326367497462076856000326864714890988589606954572784265174994186457371365562671693824),
  ((2,0,1),677436414448786976474839834817621780518453262015041252983849314184483174404386822620459359567696257545205186560)
]

theorem profile0130_10_eq :
    charges 16 priced6 (0,1,3,false,false,1,0) = profile0130_10 := by
  refine Rates.quoted fees0130 16 0 1 3 false false 1 0 _ _
    Selection.selected013_0_eq ?_
  decide +kernel

def profile0130_20 : Batch ColdJoin.Key := [
  ((0,0,0),8228142199985801304252936454652734994924153712000653729429781977179213909145568530349988372914742731125343387648),
  ((2,0,0),1354872828897573952949679669635243561036906524030082505967698628368966348808773645240918719135392515090410373120)
]

theorem profile0130_20_eq :
    charges 16 priced6 (0,1,3,false,false,2,0) = profile0130_20 := by
  refine Rates.quoted fees0130 16 0 1 3 false false 2 0 _ _
    Selection.selected013_0_eq ?_
  decide +kernel

def profile0130_21 : Batch ColdJoin.Key := [
  ((0,0,0),16456284399971602608505872909305469989848307424001307458859563954358427818291137060699976745829485462250686775296),
  ((2,0,0),2709745657795147905899359339270487122073813048060165011935397256737932697617547290481837438270785030180820746240)
]

theorem profile0130_21_eq :
    charges 16 priced6 (0,1,3,false,false,2,1) = profile0130_21 := by
  refine Rates.quoted fees0130 16 0 1 3 false false 2 1 _ _
    Selection.selected013_0_eq ?_
  decide +kernel

noncomputable def group0130 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0130_10_eq
  let b := put b _ _ profile0130_20_eq
  let b := put b _ _ profile0130_21_eq
  b

end RetainPacked2752.ColdClip.Input6
