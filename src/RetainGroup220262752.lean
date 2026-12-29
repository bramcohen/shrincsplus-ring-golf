import RetainSelected22062752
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

noncomputable def fees2202 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
      quotePanel104
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
        quotePanel108
        quotePanel112))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
      quotePanel120
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
        quotePanel127
        quotePanel134)))

def profile2202_00 : Batch ColdJoin.Key := [
  ((0,0,2),121281988016027934361520083666201247657649806128237409588203131136499908283275195764052154229034474089840640),
  ((2,0,2),366329612846511492380826410000598986539013236475811768743311828848623931797563668341532231380105997251870720)
]

theorem profile2202_00_eq :
    charges 16 priced6 (2,2,0,false,true,0,0) = profile2202_00 := by
  refine Rates.quoted fees2202 16 2 2 0 false true 0 0 _ _
    Selection.selected220_2_eq ?_
  decide +kernel

def profile2202_10 : Batch ColdJoin.Key := [
  ((0,0,1),242563976032055868723040167332402495315299612256474819176406262272999816566550391528104308458068948179681280),
  ((2,0,1),732659225693022984761652820001197973078026472951623537486623657697247863595127336683064462760211994503741440)
]

theorem profile2202_10_eq :
    charges 16 priced6 (2,2,0,false,true,1,0) = profile2202_10 := by
  refine Rates.quoted fees2202 16 2 2 0 false true 1 0 _ _
    Selection.selected220_2_eq ?_
  decide +kernel

def profile2202_11 : Batch ColdJoin.Key := [
  ((0,0,1),485127952064111737446080334664804990630599224512949638352812524545999633133100783056208616916137896359362560),
  ((2,0,1),1465318451386045969523305640002395946156052945903247074973247315394495727190254673366128925520423989007482880)
]

theorem profile2202_11_eq :
    charges 16 priced6 (2,2,0,false,true,1,1) = profile2202_11 := by
  refine Rates.quoted fees2202 16 2 2 0 false true 1 1 _ _
    Selection.selected220_2_eq ?_
  decide +kernel

def profile2202_20 : Batch ColdJoin.Key := [
  ((0,0,0),485127952064111737446080334664804990630599224512949638352812524545999633133100783056208616916137896359362560),
  ((2,0,0),1465318451386045969523305640002395946156052945903247074973247315394495727190254673366128925520423989007482880)
]

theorem profile2202_20_eq :
    charges 16 priced6 (2,2,0,false,true,2,0) = profile2202_20 := by
  refine Rates.quoted fees2202 16 2 2 0 false true 2 0 _ _
    Selection.selected220_2_eq ?_
  decide +kernel

def profile2202_21 : Batch ColdJoin.Key := [
  ((0,0,0),970255904128223474892160669329609981261198449025899276705625049091999266266201566112417233832275792718725120),
  ((2,0,0),2930636902772091939046611280004791892312105891806494149946494630788991454380509346732257851040847978014965760)
]

theorem profile2202_21_eq :
    charges 16 priced6 (2,2,0,false,true,2,1) = profile2202_21 := by
  refine Rates.quoted fees2202 16 2 2 0 false true 2 1 _ _
    Selection.selected220_2_eq ?_
  decide +kernel

noncomputable def group2202 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile2202_00_eq
  let b := put b _ _ profile2202_10_eq
  let b := put b _ _ profile2202_11_eq
  let b := put b _ _ profile2202_20_eq
  let b := put b _ _ profile2202_21_eq
  b

end RetainPacked2752.ColdClip.Input6
