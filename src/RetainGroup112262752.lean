import RetainSelected11262752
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

noncomputable def fees1122 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
      quotePanel122
      quotePanel129)
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 241))
      quotePanel136
      quotePanel139))

def profile1122_00 : Batch ColdJoin.Key := [
  ((2,0,2),22698654805120007626424661921766156474896715692023120344985748063226124560283293557584625162943445881161973760)
]

theorem profile1122_00_eq :
    charges 16 priced6 (1,1,2,false,true,0,0) = profile1122_00 := by
  refine Rates.quoted fees1122 16 1 1 2 false true 0 0 _ _
    Selection.selected112_2_eq ?_
  decide +kernel

def profile1122_10 : Batch ColdJoin.Key := [
  ((2,0,1),45397309610240015252849323843532312949793431384046240689971496126452249120566587115169250325886891762323947520)
]

theorem profile1122_10_eq :
    charges 16 priced6 (1,1,2,false,true,1,0) = profile1122_10 := by
  refine Rates.quoted fees1122 16 1 1 2 false true 1 0 _ _
    Selection.selected112_2_eq ?_
  decide +kernel

def profile1122_11 : Batch ColdJoin.Key := [
  ((2,0,1),90794619220480030505698647687064625899586862768092481379942992252904498241133174230338500651773783524647895040)
]

theorem profile1122_11_eq :
    charges 16 priced6 (1,1,2,false,true,1,1) = profile1122_11 := by
  refine Rates.quoted fees1122 16 1 1 2 false true 1 1 _ _
    Selection.selected112_2_eq ?_
  decide +kernel

def profile1122_20 : Batch ColdJoin.Key := [
  ((2,0,0),90794619220480030505698647687064625899586862768092481379942992252904498241133174230338500651773783524647895040)
]

theorem profile1122_20_eq :
    charges 16 priced6 (1,1,2,false,true,2,0) = profile1122_20 := by
  refine Rates.quoted fees1122 16 1 1 2 false true 2 0 _ _
    Selection.selected112_2_eq ?_
  decide +kernel

def profile1122_21 : Batch ColdJoin.Key := [
  ((2,0,0),181589238440960061011397295374129251799173725536184962759885984505808996482266348460677001303547567049295790080)
]

theorem profile1122_21_eq :
    charges 16 priced6 (1,1,2,false,true,2,1) = profile1122_21 := by
  refine Rates.quoted fees1122 16 1 1 2 false true 2 1 _ _
    Selection.selected112_2_eq ?_
  decide +kernel

noncomputable def group1122 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile1122_00_eq
  let b := put b _ _ profile1122_10_eq
  let b := put b _ _ profile1122_11_eq
  let b := put b _ _ profile1122_20_eq
  let b := put b _ _ profile1122_21_eq
  b

end RetainPacked2752.ColdClip.Input6
