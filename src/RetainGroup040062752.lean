import RetainSelected04062752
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

noncomputable def fees0400 : Rates priced6 :=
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

def profile0400_10 : Batch ColdJoin.Key := [
  ((0,0,1),2806351424790459469190807984939504928315057164113595146318638706351874424929112233886745490160769078857321394176),
  ((2,0,1),1648649701334144172177494679843091206271684801812684004951172294656018088984635954412366813279658031336049606656)
]

theorem profile0400_10_eq :
    charges 16 priced6 (0,4,0,false,false,1,0) = profile0400_10 := by
  refine Rates.quoted fees0400 16 0 4 0 false false 1 0 _ _
    Selection.selected040_0_eq ?_
  decide +kernel

def profile0400_20 : Batch ColdJoin.Key := [
  ((0,0,0),5612702849580918938381615969879009856630114328227190292637277412703748849858224467773490980321538157714642788352),
  ((2,0,0),3297299402668288344354989359686182412543369603625368009902344589312036177969271908824733626559316062672099213312)
]

theorem profile0400_20_eq :
    charges 16 priced6 (0,4,0,false,false,2,0) = profile0400_20 := by
  refine Rates.quoted fees0400 16 0 4 0 false false 2 0 _ _
    Selection.selected040_0_eq ?_
  decide +kernel

def profile0400_21 : Batch ColdJoin.Key := [
  ((0,0,0),11225405699161837876763231939758019713260228656454380585274554825407497699716448935546981960643076315429285576704),
  ((2,0,0),6594598805336576688709978719372364825086739207250736019804689178624072355938543817649467253118632125344198426624)
]

theorem profile0400_21_eq :
    charges 16 priced6 (0,4,0,false,false,2,1) = profile0400_21 := by
  refine Rates.quoted fees0400 16 0 4 0 false false 2 1 _ _
    Selection.selected040_0_eq ?_
  decide +kernel

noncomputable def group0400 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0400_10_eq
  let b := put b _ _ profile0400_20_eq
  let b := put b _ _ profile0400_21_eq
  b

end RetainPacked2752.ColdClip.Input6
