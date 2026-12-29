import RetainSelected02262752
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

noncomputable def fees0222 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 125))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
        quotePanel104
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
          quotePanel108
          quotePanel112))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 153))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
          quotePanel116
          quotePanel120)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 158))
          quotePanel122
          quotePanel124)))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 190))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
          quotePanel127
          quotePanel129)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
          quotePanel131
          quotePanel134))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 241))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 238))
          quotePanel136
          quotePanel138)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 246))
          quotePanel139
          quotePanel140))))

def profile0222_10 : Batch ColdJoin.Key := [
  ((0,0,1),953606069385656638568090427747426169302525686219282148899644676990277500696153531375074925943194572237129646080),
  ((2,0,1),1124456944689486364182971454037598678191430250847054131020198777004279267027841110098073044214544048448193167360)
]

theorem profile0222_10_eq :
    charges 16 priced6 (0,2,2,false,true,1,0) = profile0222_10 := by
  refine Rates.quoted fees0222 16 0 2 2 false true 1 0 _ _
    Selection.selected022_2_eq ?_
  decide +kernel

def profile0222_20 : Batch ColdJoin.Key := [
  ((0,0,0),1907212138771313277136180855494852338605051372438564297799289353980555001392307062750149851886389144474259292160),
  ((2,0,0),2248913889378972728365942908075197356382860501694108262040397554008558534055682220196146088429088096896386334720)
]

theorem profile0222_20_eq :
    charges 16 priced6 (0,2,2,false,true,2,0) = profile0222_20 := by
  refine Rates.quoted fees0222 16 0 2 2 false true 2 0 _ _
    Selection.selected022_2_eq ?_
  decide +kernel

def profile0222_21 : Batch ColdJoin.Key := [
  ((0,0,0),3814424277542626554272361710989704677210102744877128595598578707961110002784614125500299703772778288948518584320),
  ((2,0,0),4497827778757945456731885816150394712765721003388216524080795108017117068111364440392292176858176193792772669440)
]

theorem profile0222_21_eq :
    charges 16 priced6 (0,2,2,false,true,2,1) = profile0222_21 := by
  refine Rates.quoted fees0222 16 0 2 2 false true 2 1 _ _
    Selection.selected022_2_eq ?_
  decide +kernel

noncomputable def group0222 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0222_10_eq
  let b := put b _ _ profile0222_20_eq
  let b := put b _ _ profile0222_21_eq
  b

end RetainPacked2752.ColdClip.Input6
