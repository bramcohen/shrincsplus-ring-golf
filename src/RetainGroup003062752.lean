import RetainSelected00362752
import RetainSample00162752
import RetainPricePack1462752
import RetainPricePack1562752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0030 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 44))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 28))
      quotePanel47
      quotePanel51)
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 60))
      quotePanel55
      quotePanel59))

def profile0030_10 : Batch ColdJoin.Key := [
  ((0,0,2),28337743158576292765453882641712280025503836978799043906103331761871075713810517813794700406049765588992)
]

theorem profile0030_10_eq :
    charges 16 priced6 (0,0,3,false,false,1,0) = profile0030_10 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 1 0 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_20 : Batch ColdJoin.Key := [
  ((0,0,1),56675486317152585530907765283424560051007673957598087812206663523742151427621035627589400812099531177984)
]

theorem profile0030_20_eq :
    charges 16 priced6 (0,0,3,false,false,2,0) = profile0030_20 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 2 0 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_21 : Batch ColdJoin.Key := [
  ((0,0,1),113350972634305171061815530566849120102015347915196175624413327047484302855242071255178801624199062355968)
]

theorem profile0030_21_eq :
    charges 16 priced6 (0,0,3,false,false,2,1) = profile0030_21 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 2 1 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_30 : Batch ColdJoin.Key := [
  ((0,0,0),113350972634305171061815530566849120102015347915196175624413327047484302855242071255178801624199062355968)
]

theorem profile0030_30_eq :
    charges 16 priced6 (0,0,3,false,false,3,0) = profile0030_30 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 3 0 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_31 : Batch ColdJoin.Key := [
  ((0,0,0),226701945268610342123631061133698240204030695830392351248826654094968605710484142510357603248398124711936)
]

theorem profile0030_31_eq :
    charges 16 priced6 (0,0,3,false,false,3,1) = profile0030_31 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 3 1 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_32 : Batch ColdJoin.Key := [
  ((0,0,0),906807781074441368494524244534792960816122783321569404995306616379874422841936570041430412993592498847744)
]

theorem profile0030_32_eq :
    charges 16 priced6 (0,0,3,false,false,3,2) = profile0030_32 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 3 2 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

def profile0030_33 : Batch ColdJoin.Key := [
  ((0,0,0),453403890537220684247262122267396480408061391660784702497653308189937211420968285020715206496796249423872)
]

theorem profile0030_33_eq :
    charges 16 priced6 (0,0,3,false,false,3,3) = profile0030_33 := by
  refine Rates.quoted fees0030 16 0 0 3 false false 3 3 _ _
    Selection.selected003_0_eq ?_
  decide +kernel

noncomputable def group0030 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0030_10_eq
  let b := put b _ _ profile0030_20_eq
  let b := put b _ _ profile0030_21_eq
  let b := put b _ _ profile0030_30_eq
  let b := put b _ _ profile0030_31_eq
  let b := put b _ _ profile0030_32_eq
  let b := put b _ _ profile0030_33_eq
  b

end RetainPacked2752.ColdClip.Input6
