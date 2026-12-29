import RetainSelected12162752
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

noncomputable def fees1212 : Rates priced6 :=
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

def profile1212_00 : Batch ColdJoin.Key := [
  ((0,0,2),7895182028696666638752486815573671599938328009843689129345135705848957597718677349001239420249988012109987840),
  ((2,0,2),17288725831508019478472399820680451292069343075032731357541663401975998499406912562301023661061680155256422400)
]

theorem profile1212_00_eq :
    charges 16 priced6 (1,2,1,false,true,0,0) = profile1212_00 := by
  refine Rates.quoted fees1212 16 1 2 1 false true 0 0 _ _
    Selection.selected121_2_eq ?_
  decide +kernel

def profile1212_10 : Batch ColdJoin.Key := [
  ((0,0,1),15790364057393333277504973631147343199876656019687378258690271411697915195437354698002478840499976024219975680),
  ((2,0,1),34577451663016038956944799641360902584138686150065462715083326803951996998813825124602047322123360310512844800)
]

theorem profile1212_10_eq :
    charges 16 priced6 (1,2,1,false,true,1,0) = profile1212_10 := by
  refine Rates.quoted fees1212 16 1 2 1 false true 1 0 _ _
    Selection.selected121_2_eq ?_
  decide +kernel

def profile1212_11 : Batch ColdJoin.Key := [
  ((0,0,1),31580728114786666555009947262294686399753312039374756517380542823395830390874709396004957680999952048439951360),
  ((2,0,1),69154903326032077913889599282721805168277372300130925430166653607903993997627650249204094644246720621025689600)
]

theorem profile1212_11_eq :
    charges 16 priced6 (1,2,1,false,true,1,1) = profile1212_11 := by
  refine Rates.quoted fees1212 16 1 2 1 false true 1 1 _ _
    Selection.selected121_2_eq ?_
  decide +kernel

def profile1212_20 : Batch ColdJoin.Key := [
  ((0,0,0),31580728114786666555009947262294686399753312039374756517380542823395830390874709396004957680999952048439951360),
  ((2,0,0),69154903326032077913889599282721805168277372300130925430166653607903993997627650249204094644246720621025689600)
]

theorem profile1212_20_eq :
    charges 16 priced6 (1,2,1,false,true,2,0) = profile1212_20 := by
  refine Rates.quoted fees1212 16 1 2 1 false true 2 0 _ _
    Selection.selected121_2_eq ?_
  decide +kernel

def profile1212_21 : Batch ColdJoin.Key := [
  ((0,0,0),63161456229573333110019894524589372799506624078749513034761085646791660781749418792009915361999904096879902720),
  ((2,0,0),138309806652064155827779198565443610336554744600261850860333307215807987995255300498408189288493441242051379200)
]

theorem profile1212_21_eq :
    charges 16 priced6 (1,2,1,false,true,2,1) = profile1212_21 := by
  refine Rates.quoted fees1212 16 1 2 1 false true 2 1 _ _
    Selection.selected121_2_eq ?_
  decide +kernel

noncomputable def group1212 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile1212_00_eq
  let b := put b _ _ profile1212_10_eq
  let b := put b _ _ profile1212_11_eq
  let b := put b _ _ profile1212_20_eq
  let b := put b _ _ profile1212_21_eq
  b

end RetainPacked2752.ColdClip.Input6
