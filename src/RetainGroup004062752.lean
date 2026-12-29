import RetainSelected00462752
import RetainSample00162752
import RetainPricePack1862752
import RetainPricePack1962752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0040 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 44))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 28))
      quotePanel88
      quotePanel92)
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 60))
      quotePanel96
      quotePanel100))

def profile0040_10 : Batch ColdJoin.Key := [

]

theorem profile0040_10_eq :
    charges 16 priced6 (0,0,4,false,false,1,0) = profile0040_10 := by
  refine Rates.quoted fees0040 16 0 0 4 false false 1 0 _ _
    Selection.selected004_0_eq ?_
  decide +kernel

def profile0040_20 : Batch ColdJoin.Key := [

]

theorem profile0040_20_eq :
    charges 16 priced6 (0,0,4,false,false,2,0) = profile0040_20 := by
  refine Rates.quoted fees0040 16 0 0 4 false false 2 0 _ _
    Selection.selected004_0_eq ?_
  decide +kernel

def profile0040_21 : Batch ColdJoin.Key := [

]

theorem profile0040_21_eq :
    charges 16 priced6 (0,0,4,false,false,2,1) = profile0040_21 := by
  refine Rates.quoted fees0040 16 0 0 4 false false 2 1 _ _
    Selection.selected004_0_eq ?_
  decide +kernel

noncomputable def group0040 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0040_10_eq
  let b := put b _ _ profile0040_20_eq
  let b := put b _ _ profile0040_21_eq
  b

end RetainPacked2752.ColdClip.Input6
