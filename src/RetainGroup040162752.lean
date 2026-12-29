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

noncomputable def fees0401 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 94))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 45))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 21))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 13))
          quotePanel87
          quotePanel89)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 29))
          quotePanel91
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 37))
            quotePanel93
            quotePanel95)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 73))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 53))
          quotePanel97
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 61))
            quotePanel99
            quotePanel101))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 78))
          quotePanel103
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 89))
            quotePanel105
            quotePanel107))))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 145))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 110))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 105))
          quotePanel109
          quotePanel111)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 121))
          quotePanel113
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 126))
            quotePanel115
            quotePanel117)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 182))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 150))
          quotePanel119
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 177))
            quotePanel121
            quotePanel126))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 225))
          quotePanel128
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 230))
            quotePanel133
            quotePanel135)))))

def profile0401_10 : Batch ColdJoin.Key := [
  ((0,0,1),906311569316038677459391873592947787370685806430321740303548237124769339210602067130606992863515534335060869120),
  ((2,0,1),753668811705222636334445005377753848556601567112589333126910968833219188617547953910000539449000201947525939200)
]

theorem profile0401_10_eq :
    charges 16 priced6 (0,4,0,true,false,1,0) = profile0401_10 := by
  refine Rates.quoted fees0401 16 0 4 0 true false 1 0 _ _
    Selection.selected040_1_eq ?_
  decide +kernel

def profile0401_20 : Batch ColdJoin.Key := [
  ((0,0,0),1812623138632077354918783747185895574741371612860643480607096474249538678421204134261213985727031068670121738240),
  ((2,0,0),1507337623410445272668890010755507697113203134225178666253821937666438377235095907820001078898000403895051878400)
]

theorem profile0401_20_eq :
    charges 16 priced6 (0,4,0,true,false,2,0) = profile0401_20 := by
  refine Rates.quoted fees0401 16 0 4 0 true false 2 0 _ _
    Selection.selected040_1_eq ?_
  decide +kernel

def profile0401_21 : Batch ColdJoin.Key := [
  ((0,0,0),3625246277264154709837567494371791149482743225721286961214192948499077356842408268522427971454062137340243476480),
  ((2,0,0),3014675246820890545337780021511015394226406268450357332507643875332876754470191815640002157796000807790103756800)
]

theorem profile0401_21_eq :
    charges 16 priced6 (0,4,0,true,false,2,1) = profile0401_21 := by
  refine Rates.quoted fees0401 16 0 4 0 true false 2 1 _ _
    Selection.selected040_1_eq ?_
  decide +kernel

noncomputable def group0401 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0401_10_eq
  let b := put b _ _ profile0401_20_eq
  let b := put b _ _ profile0401_21_eq
  b

end RetainPacked2752.ColdClip.Input6
