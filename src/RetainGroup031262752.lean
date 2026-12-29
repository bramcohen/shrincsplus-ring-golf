import RetainSelected03162752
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

noncomputable def fees0312 : Rates priced6 :=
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

def profile0312_10 : Batch ColdJoin.Key := [
  ((0,0,1),1180189750673380514104157878343728765679213603477000358794666561024968899951749607318882458224807110376905768960),
  ((2,0,1),1146937763575155514273228474839821529594684739898871070335602345692259622970194548156133063798302801282326855680)
]

theorem profile0312_10_eq :
    charges 16 priced6 (0,3,1,false,true,1,0) = profile0312_10 := by
  refine Rates.quoted fees0312 16 0 3 1 false true 1 0 _ _
    Selection.selected031_2_eq ?_
  decide +kernel

def profile0312_20 : Batch ColdJoin.Key := [
  ((0,0,0),2360379501346761028208315756687457531358427206954000717589333122049937799903499214637764916449614220753811537920),
  ((2,0,0),2293875527150311028546456949679643059189369479797742140671204691384519245940389096312266127596605602564653711360)
]

theorem profile0312_20_eq :
    charges 16 priced6 (0,3,1,false,true,2,0) = profile0312_20 := by
  refine Rates.quoted fees0312 16 0 3 1 false true 2 0 _ _
    Selection.selected031_2_eq ?_
  decide +kernel

def profile0312_21 : Batch ColdJoin.Key := [
  ((0,0,0),4720759002693522056416631513374915062716854413908001435178666244099875599806998429275529832899228441507623075840),
  ((2,0,0),4587751054300622057092913899359286118378738959595484281342409382769038491880778192624532255193211205129307422720)
]

theorem profile0312_21_eq :
    charges 16 priced6 (0,3,1,false,true,2,1) = profile0312_21 := by
  refine Rates.quoted fees0312 16 0 3 1 false true 2 1 _ _
    Selection.selected031_2_eq ?_
  decide +kernel

noncomputable def group0312 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0312_10_eq
  let b := put b _ _ profile0312_20_eq
  let b := put b _ _ profile0312_21_eq
  b

end RetainPacked2752.ColdClip.Input6
