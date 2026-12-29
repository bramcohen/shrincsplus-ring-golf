import RetainSelected13062752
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

noncomputable def fees1302 : Rates priced6 :=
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

def profile1302_00 : Batch ColdJoin.Key := [
  ((0,0,2),6742841283804658727455070085591913119062080256416474705103639170444099668331056270946499470921295970892677120),
  ((2,0,2),13952350181804298094274699052279758732235660000256956485249625194262931627866283317439307457340039788627886080)
]

theorem profile1302_00_eq :
    charges 16 priced6 (1,3,0,false,true,0,0) = profile1302_00 := by
  refine Rates.quoted fees1302 16 1 3 0 false true 0 0 _ _
    Selection.selected130_2_eq ?_
  decide +kernel

def profile1302_10 : Batch ColdJoin.Key := [
  ((0,0,1),13485682567609317454910140171183826238124160512832949410207278340888199336662112541892998941842591941785354240),
  ((2,0,1),27904700363608596188549398104559517464471320000513912970499250388525863255732566634878614914680079577255772160)
]

theorem profile1302_10_eq :
    charges 16 priced6 (1,3,0,false,true,1,0) = profile1302_10 := by
  refine Rates.quoted fees1302 16 1 3 0 false true 1 0 _ _
    Selection.selected130_2_eq ?_
  decide +kernel

def profile1302_11 : Batch ColdJoin.Key := [
  ((0,0,1),26971365135218634909820280342367652476248321025665898820414556681776398673324225083785997883685183883570708480),
  ((2,0,1),55809400727217192377098796209119034928942640001027825940998500777051726511465133269757229829360159154511544320)
]

theorem profile1302_11_eq :
    charges 16 priced6 (1,3,0,false,true,1,1) = profile1302_11 := by
  refine Rates.quoted fees1302 16 1 3 0 false true 1 1 _ _
    Selection.selected130_2_eq ?_
  decide +kernel

def profile1302_20 : Batch ColdJoin.Key := [
  ((0,0,0),26971365135218634909820280342367652476248321025665898820414556681776398673324225083785997883685183883570708480),
  ((2,0,0),55809400727217192377098796209119034928942640001027825940998500777051726511465133269757229829360159154511544320)
]

theorem profile1302_20_eq :
    charges 16 priced6 (1,3,0,false,true,2,0) = profile1302_20 := by
  refine Rates.quoted fees1302 16 1 3 0 false true 2 0 _ _
    Selection.selected130_2_eq ?_
  decide +kernel

def profile1302_21 : Batch ColdJoin.Key := [
  ((0,0,0),53942730270437269819640560684735304952496642051331797640829113363552797346648450167571995767370367767141416960),
  ((2,0,0),111618801454434384754197592418238069857885280002055651881997001554103453022930266539514459658720318309023088640)
]

theorem profile1302_21_eq :
    charges 16 priced6 (1,3,0,false,true,2,1) = profile1302_21 := by
  refine Rates.quoted fees1302 16 1 3 0 false true 2 1 _ _
    Selection.selected130_2_eq ?_
  decide +kernel

noncomputable def group1302 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile1302_00_eq
  let b := put b _ _ profile1302_10_eq
  let b := put b _ _ profile1302_11_eq
  let b := put b _ _ profile1302_20_eq
  let b := put b _ _ profile1302_21_eq
  b

end RetainPacked2752.ColdClip.Input6
