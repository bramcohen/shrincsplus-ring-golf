import RetainSelected04062752
import RetainSample00162752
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

noncomputable def fees0402 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 125))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
      quotePanel104
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
        quotePanel108
        quotePanel112))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
        quotePanel116
        quotePanel120)
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
        quotePanel127
        quotePanel134)))

def profile0402_10 : Batch ColdJoin.Key := [
  ((0,0,1),723703445697827222128157720813111557907819587525129285854283674630962095724247905156626972361012099923165839360),
  ((2,0,1),832469593390004143595018760892994159223204162272476609732347336531086702168948923218262414106946086613351137280)
]

theorem profile0402_10_eq :
    charges 16 priced6 (0,4,0,false,true,1,0) = profile0402_10 := by
  refine Rates.quoted fees0402 16 0 4 0 false true 1 0 _ _
    Selection.selected040_2_eq ?_
  decide +kernel

def profile0402_20 : Batch ColdJoin.Key := [
  ((0,0,0),1447406891395654444256315441626223115815639175050258571708567349261924191448495810313253944722024199846331678720),
  ((2,0,0),1664939186780008287190037521785988318446408324544953219464694673062173404337897846436524828213892173226702274560)
]

theorem profile0402_20_eq :
    charges 16 priced6 (0,4,0,false,true,2,0) = profile0402_20 := by
  refine Rates.quoted fees0402 16 0 4 0 false true 2 0 _ _
    Selection.selected040_2_eq ?_
  decide +kernel

def profile0402_21 : Batch ColdJoin.Key := [
  ((0,0,0),2894813782791308888512630883252446231631278350100517143417134698523848382896991620626507889444048399692663357440),
  ((2,0,0),3329878373560016574380075043571976636892816649089906438929389346124346808675795692873049656427784346453404549120)
]

theorem profile0402_21_eq :
    charges 16 priced6 (0,4,0,false,true,2,1) = profile0402_21 := by
  refine Rates.quoted fees0402 16 0 4 0 false true 2 1 _ _
    Selection.selected040_2_eq ?_
  decide +kernel

noncomputable def group0402 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0402_10_eq
  let b := put b _ _ profile0402_20_eq
  let b := put b _ _ profile0402_21_eq
  b

end RetainPacked2752.ColdClip.Input6
