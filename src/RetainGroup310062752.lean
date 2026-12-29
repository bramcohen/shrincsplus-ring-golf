import RetainSelected31062752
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

noncomputable def fees3100 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 72))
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
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 120))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 88))
        quotePanel102
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 104))
          quotePanel106
          quotePanel110))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 176))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 144))
          quotePanel114
          quotePanel118)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 224))
          quotePanel125
          quotePanel132))))

def profile3100_00 : Batch ColdJoin.Key := [
  ((0,0,2),1934895430795499480546887183888490073936945525052605025210540769015863361430322684040230388868164799665350144),
  ((2,0,2),3991061241921547014107493100472858849361262865393916229450154080437987907951595456934443054788068441420754176)
]

theorem profile3100_00_eq :
    charges 16 priced6 (3,1,0,false,false,0,0) = profile3100_00 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 0 0 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_10 : Batch ColdJoin.Key := [
  ((0,0,1),3869790861590998961093774367776980147873891050105210050421081538031726722860645368080460777736329599330700288),
  ((2,0,1),7982122483843094028214986200945717698722525730787832458900308160875975815903190913868886109576136882841508352)
]

theorem profile3100_10_eq :
    charges 16 priced6 (3,1,0,false,false,1,0) = profile3100_10 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 1 0 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_11 : Batch ColdJoin.Key := [
  ((0,0,1),7739581723181997922187548735553960295747782100210420100842163076063453445721290736160921555472659198661400576),
  ((2,0,1),15964244967686188056429972401891435397445051461575664917800616321751951631806381827737772219152273765683016704)
]

theorem profile3100_11_eq :
    charges 16 priced6 (3,1,0,false,false,1,1) = profile3100_11 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 1 1 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_13 : Batch ColdJoin.Key := [
  ((0,0,1),15479163446363995844375097471107920591495564200420840201684326152126906891442581472321843110945318397322801152),
  ((2,0,1),31928489935372376112859944803782870794890102923151329835601232643503903263612763655475544438304547531366033408)
]

theorem profile3100_13_eq :
    charges 16 priced6 (3,1,0,false,false,1,3) = profile3100_13 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 1 3 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_20 : Batch ColdJoin.Key := [
  ((0,0,0),7739581723181997922187548735553960295747782100210420100842163076063453445721290736160921555472659198661400576),
  ((2,0,0),15964244967686188056429972401891435397445051461575664917800616321751951631806381827737772219152273765683016704)
]

theorem profile3100_20_eq :
    charges 16 priced6 (3,1,0,false,false,2,0) = profile3100_20 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 2 0 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_21 : Batch ColdJoin.Key := [
  ((0,0,0),15479163446363995844375097471107920591495564200420840201684326152126906891442581472321843110945318397322801152),
  ((2,0,0),31928489935372376112859944803782870794890102923151329835601232643503903263612763655475544438304547531366033408)
]

theorem profile3100_21_eq :
    charges 16 priced6 (3,1,0,false,false,2,1) = profile3100_21 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 2 1 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_22 : Batch ColdJoin.Key := [
  ((0,0,0),61916653785455983377500389884431682365982256801683360806737304608507627565770325889287372443781273589291204608),
  ((2,0,0),127713959741489504451439779215131483179560411692605319342404930574015613054451054621902177753218190125464133632)
]

theorem profile3100_22_eq :
    charges 16 priced6 (3,1,0,false,false,2,2) = profile3100_22 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 2 2 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

def profile3100_23 : Batch ColdJoin.Key := [
  ((0,0,0),30958326892727991688750194942215841182991128400841680403368652304253813782885162944643686221890636794645602304),
  ((2,0,0),63856979870744752225719889607565741589780205846302659671202465287007806527225527310951088876609095062732066816)
]

theorem profile3100_23_eq :
    charges 16 priced6 (3,1,0,false,false,2,3) = profile3100_23 := by
  refine Rates.quoted fees3100 16 3 1 0 false false 2 3 _ _
    Selection.selected310_0_eq ?_
  decide +kernel

noncomputable def group3100 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile3100_00_eq
  let b := put b _ _ profile3100_10_eq
  let b := put b _ _ profile3100_11_eq
  let b := put b _ _ profile3100_13_eq
  let b := put b _ _ profile3100_20_eq
  let b := put b _ _ profile3100_21_eq
  let b := put b _ _ profile3100_22_eq
  let b := put b _ _ profile3100_23_eq
  b

end RetainPacked2752.ColdClip.Input6
