import RetainSelected01362752
import RetainSample00162752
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

noncomputable def fees0132 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
    quotePanel122
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
      quotePanel129
      quotePanel136))

def profile0132_10 : Batch ColdJoin.Key := [
  ((2,0,1),677436414448786976474839834817621780518453262015041252983849314184483174404386822620459359567696257545205186560)
]

theorem profile0132_10_eq :
    charges 16 priced6 (0,1,3,false,true,1,0) = profile0132_10 := by
  refine Rates.quoted fees0132 16 0 1 3 false true 1 0 _ _
    Selection.selected013_2_eq ?_
  decide +kernel

def profile0132_20 : Batch ColdJoin.Key := [
  ((2,0,0),1354872828897573952949679669635243561036906524030082505967698628368966348808773645240918719135392515090410373120)
]

theorem profile0132_20_eq :
    charges 16 priced6 (0,1,3,false,true,2,0) = profile0132_20 := by
  refine Rates.quoted fees0132 16 0 1 3 false true 2 0 _ _
    Selection.selected013_2_eq ?_
  decide +kernel

def profile0132_21 : Batch ColdJoin.Key := [
  ((2,0,0),2709745657795147905899359339270487122073813048060165011935397256737932697617547290481837438270785030180820746240)
]

theorem profile0132_21_eq :
    charges 16 priced6 (0,1,3,false,true,2,1) = profile0132_21 := by
  refine Rates.quoted fees0132 16 0 1 3 false true 2 1 _ _
    Selection.selected013_2_eq ?_
  decide +kernel

noncomputable def group0132 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0132_10_eq
  let b := put b _ _ profile0132_20_eq
  let b := put b _ _ profile0132_21_eq
  b

end RetainPacked2752.ColdClip.Input6
