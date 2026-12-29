import RetainSelected10362752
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

noncomputable def fees1032 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
      quotePanel122
      quotePanel129)
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 241))
      quotePanel136
      quotePanel139))

def profile1032_00 : Batch ColdJoin.Key := [
  ((2,0,2),263353314062821449093773695335342937562559402683570346024315720190855302801281939743891093753308584677543772160)
]

theorem profile1032_00_eq :
    charges 16 priced6 (1,0,3,false,true,0,0) = profile1032_00 := by
  refine Rates.quoted fees1032 16 1 0 3 false true 0 0 _ _
    Selection.selected103_2_eq ?_
  decide +kernel

def profile1032_10 : Batch ColdJoin.Key := [
  ((2,0,1),526706628125642898187547390670685875125118805367140692048631440381710605602563879487782187506617169355087544320)
]

theorem profile1032_10_eq :
    charges 16 priced6 (1,0,3,false,true,1,0) = profile1032_10 := by
  refine Rates.quoted fees1032 16 1 0 3 false true 1 0 _ _
    Selection.selected103_2_eq ?_
  decide +kernel

def profile1032_11 : Batch ColdJoin.Key := [
  ((2,0,1),1053413256251285796375094781341371750250237610734281384097262880763421211205127758975564375013234338710175088640)
]

theorem profile1032_11_eq :
    charges 16 priced6 (1,0,3,false,true,1,1) = profile1032_11 := by
  refine Rates.quoted fees1032 16 1 0 3 false true 1 1 _ _
    Selection.selected103_2_eq ?_
  decide +kernel

def profile1032_20 : Batch ColdJoin.Key := [
  ((2,0,0),1053413256251285796375094781341371750250237610734281384097262880763421211205127758975564375013234338710175088640)
]

theorem profile1032_20_eq :
    charges 16 priced6 (1,0,3,false,true,2,0) = profile1032_20 := by
  refine Rates.quoted fees1032 16 1 0 3 false true 2 0 _ _
    Selection.selected103_2_eq ?_
  decide +kernel

def profile1032_21 : Batch ColdJoin.Key := [
  ((2,0,0),2106826512502571592750189562682743500500475221468562768194525761526842422410255517951128750026468677420350177280)
]

theorem profile1032_21_eq :
    charges 16 priced6 (1,0,3,false,true,2,1) = profile1032_21 := by
  refine Rates.quoted fees1032 16 1 0 3 false true 2 1 _ _
    Selection.selected103_2_eq ?_
  decide +kernel

noncomputable def group1032 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile1032_00_eq
  let b := put b _ _ profile1032_10_eq
  let b := put b _ _ profile1032_11_eq
  let b := put b _ _ profile1032_20_eq
  let b := put b _ _ profile1032_21_eq
  b

end RetainPacked2752.ColdClip.Input6
