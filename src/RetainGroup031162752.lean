import RetainSelected03162752
import RetainSample00162752
import RetainPricePack1862752
import RetainPricePack1962752
import RetainPricePack2062752
import RetainPricePack2162752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0311 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 61))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 29))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 13))
        quotePanel87
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 21))
          quotePanel89
          quotePanel91))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 45))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 37))
          quotePanel93
          quotePanel95)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 53))
          quotePanel97
          quotePanel99)))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 121))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 89))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 73))
          quotePanel101
          quotePanel103)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 105))
          quotePanel107
          quotePanel111))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 177))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 145))
          quotePanel115
          quotePanel119)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 225))
          quotePanel126
          quotePanel133))))

def profile0311_10 : Batch ColdJoin.Key := [
  ((0,0,1),752811310867198389320572385924723017956520043420590974880268111626771394035652936569374854372855706319639019520),
  ((2,0,1),199111447949177140633398379108398331458287712148655099560241230576005223304951561564792267069608778800866263040)
]

theorem profile0311_10_eq :
    charges 16 priced6 (0,3,1,true,false,1,0) = profile0311_10 := by
  refine Rates.quoted fees0311 16 0 3 1 true false 1 0 _ _
    Selection.selected031_1_eq ?_
  decide +kernel

def profile0311_20 : Batch ColdJoin.Key := [
  ((0,0,0),1505622621734396778641144771849446035913040086841181949760536223253542788071305873138749708745711412639278039040),
  ((2,0,0),398222895898354281266796758216796662916575424297310199120482461152010446609903123129584534139217557601732526080)
]

theorem profile0311_20_eq :
    charges 16 priced6 (0,3,1,true,false,2,0) = profile0311_20 := by
  refine Rates.quoted fees0311 16 0 3 1 true false 2 0 _ _
    Selection.selected031_1_eq ?_
  decide +kernel

def profile0311_21 : Batch ColdJoin.Key := [
  ((0,0,0),3011245243468793557282289543698892071826080173682363899521072446507085576142611746277499417491422825278556078080),
  ((2,0,0),796445791796708562533593516433593325833150848594620398240964922304020893219806246259169068278435115203465052160)
]

theorem profile0311_21_eq :
    charges 16 priced6 (0,3,1,true,false,2,1) = profile0311_21 := by
  refine Rates.quoted fees0311 16 0 3 1 true false 2 1 _ _
    Selection.selected031_1_eq ?_
  decide +kernel

noncomputable def group0311 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0311_10_eq
  let b := put b _ _ profile0311_20_eq
  let b := put b _ _ profile0311_21_eq
  b

end RetainPacked2752.ColdClip.Input6
