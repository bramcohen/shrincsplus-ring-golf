import RetainSelected20262752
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

noncomputable def fees2022 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
      quotePanel122
      quotePanel129)
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 241))
      quotePanel136
      quotePanel139))

def profile2022_00 : Batch ColdJoin.Key := [
  ((2,0,2),3655476212763630745596240107666256836153367852934162479678463158554847101399618859371653602146738869339914240)
]

theorem profile2022_00_eq :
    charges 16 priced6 (2,0,2,false,true,0,0) = profile2022_00 := by
  refine Rates.quoted fees2022 16 2 0 2 false true 0 0 _ _
    Selection.selected202_2_eq ?_
  decide +kernel

def profile2022_10 : Batch ColdJoin.Key := [
  ((2,0,1),7310952425527261491192480215332513672306735705868324959356926317109694202799237718743307204293477738679828480)
]

theorem profile2022_10_eq :
    charges 16 priced6 (2,0,2,false,true,1,0) = profile2022_10 := by
  refine Rates.quoted fees2022 16 2 0 2 false true 1 0 _ _
    Selection.selected202_2_eq ?_
  decide +kernel

def profile2022_11 : Batch ColdJoin.Key := [
  ((2,0,1),14621904851054522982384960430665027344613471411736649918713852634219388405598475437486614408586955477359656960)
]

theorem profile2022_11_eq :
    charges 16 priced6 (2,0,2,false,true,1,1) = profile2022_11 := by
  refine Rates.quoted fees2022 16 2 0 2 false true 1 1 _ _
    Selection.selected202_2_eq ?_
  decide +kernel

def profile2022_20 : Batch ColdJoin.Key := [
  ((2,0,0),14621904851054522982384960430665027344613471411736649918713852634219388405598475437486614408586955477359656960)
]

theorem profile2022_20_eq :
    charges 16 priced6 (2,0,2,false,true,2,0) = profile2022_20 := by
  refine Rates.quoted fees2022 16 2 0 2 false true 2 0 _ _
    Selection.selected202_2_eq ?_
  decide +kernel

def profile2022_21 : Batch ColdJoin.Key := [
  ((2,0,0),29243809702109045964769920861330054689226942823473299837427705268438776811196950874973228817173910954719313920)
]

theorem profile2022_21_eq :
    charges 16 priced6 (2,0,2,false,true,2,1) = profile2022_21 := by
  refine Rates.quoted fees2022 16 2 0 2 false true 2 1 _ _
    Selection.selected202_2_eq ?_
  decide +kernel

noncomputable def group2022 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile2022_00_eq
  let b := put b _ _ profile2022_10_eq
  let b := put b _ _ profile2022_11_eq
  let b := put b _ _ profile2022_20_eq
  let b := put b _ _ profile2022_21_eq
  b

end RetainPacked2752.ColdClip.Input6
