import RetainSelected02262752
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

noncomputable def fees0220 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 125))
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
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 77))
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 72))
            quotePanel100
            quotePanel102)
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 88))
            quotePanel104
            quotePanel106))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 104))
            quotePanel108
            quotePanel110)
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 120))
            quotePanel112
            quotePanel114))))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 153))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 144))
          quotePanel116
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
            quotePanel118
            quotePanel120))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 176))
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 158))
            quotePanel122
            quotePanel124)
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
            quotePanel125
            quotePanel127)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 224))
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 190))
            quotePanel129
            quotePanel131)
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
            quotePanel132
            quotePanel134))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 241))
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 238))
            quotePanel136
            quotePanel138)
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 246))
            quotePanel139
            quotePanel140)))))

def profile0220_10 : Batch ColdJoin.Key := [
  ((0,0,1),7249011509385258076187786387364082326632326326433745003065532642952539430162527240969819713280942581392706895872),
  ((2,0,1),2566333204526103400533711426577311012884312493730966819959810541936204302222350262112075920691291762274986885120)
]

theorem profile0220_10_eq :
    charges 16 priced6 (0,2,2,false,false,1,0) = profile0220_10 := by
  refine Rates.quoted fees0220 16 0 2 2 false false 1 0 _ _
    Selection.selected022_0_eq ?_
  decide +kernel

def profile0220_20 : Batch ColdJoin.Key := [
  ((0,0,0),14498023018770516152375572774728164653264652652867490006131065285905078860325054481939639426561885162785413791744),
  ((2,0,0),5132666409052206801067422853154622025768624987461933639919621083872408604444700524224151841382583524549973770240)
]

theorem profile0220_20_eq :
    charges 16 priced6 (0,2,2,false,false,2,0) = profile0220_20 := by
  refine Rates.quoted fees0220 16 0 2 2 false false 2 0 _ _
    Selection.selected022_0_eq ?_
  decide +kernel

def profile0220_21 : Batch ColdJoin.Key := [
  ((0,0,0),28996046037541032304751145549456329306529305305734980012262130571810157720650108963879278853123770325570827583488),
  ((2,0,0),10265332818104413602134845706309244051537249974923867279839242167744817208889401048448303682765167049099947540480)
]

theorem profile0220_21_eq :
    charges 16 priced6 (0,2,2,false,false,2,1) = profile0220_21 := by
  refine Rates.quoted fees0220 16 0 2 2 false false 2 1 _ _
    Selection.selected022_0_eq ?_
  decide +kernel

noncomputable def group0220 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0220_10_eq
  let b := put b _ _ profile0220_20_eq
  let b := put b _ _ profile0220_21_eq
  b

end RetainPacked2752.ColdClip.Input6
