import RetainSelected40062752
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

noncomputable def fees4000 : Rates priced6 :=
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

def profile4000_00 : Batch ColdJoin.Key := [
  ((0,0,2),262450281664694068760961589622674535140273955569183483204330636576767407012659753912987652486184486730776832),
  ((2,0,2),690161552463479964560958387252993316107915625032557526606443173375118935355416922441349588009133077271813632)
]

theorem profile4000_00_eq :
    charges 16 priced6 (4,0,0,false,false,0,0) = profile4000_00 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 0 0 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_10 : Batch ColdJoin.Key := [
  ((0,0,1),524900563329388137521923179245349070280547911138366966408661273153534814025319507825975304972368973461553664),
  ((2,0,1),1380323104926959929121916774505986632215831250065115053212886346750237870710833844882699176018266154543627264)
]

theorem profile4000_10_eq :
    charges 16 priced6 (4,0,0,false,false,1,0) = profile4000_10 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 1 0 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_11 : Batch ColdJoin.Key := [
  ((0,0,1),1049801126658776275043846358490698140561095822276733932817322546307069628050639015651950609944737946923107328),
  ((2,0,1),2760646209853919858243833549011973264431662500130230106425772693500475741421667689765398352036532309087254528)
]

theorem profile4000_11_eq :
    charges 16 priced6 (4,0,0,false,false,1,1) = profile4000_11 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 1 1 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_13 : Batch ColdJoin.Key := [
  ((0,0,1),2099602253317552550087692716981396281122191644553467865634645092614139256101278031303901219889475893846214656),
  ((2,0,1),5521292419707839716487667098023946528863325000260460212851545387000951482843335379530796704073064618174509056)
]

theorem profile4000_13_eq :
    charges 16 priced6 (4,0,0,false,false,1,3) = profile4000_13 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 1 3 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_20 : Batch ColdJoin.Key := [
  ((0,0,0),1049801126658776275043846358490698140561095822276733932817322546307069628050639015651950609944737946923107328),
  ((2,0,0),2760646209853919858243833549011973264431662500130230106425772693500475741421667689765398352036532309087254528)
]

theorem profile4000_20_eq :
    charges 16 priced6 (4,0,0,false,false,2,0) = profile4000_20 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 2 0 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_21 : Batch ColdJoin.Key := [
  ((0,0,0),2099602253317552550087692716981396281122191644553467865634645092614139256101278031303901219889475893846214656),
  ((2,0,0),5521292419707839716487667098023946528863325000260460212851545387000951482843335379530796704073064618174509056)
]

theorem profile4000_21_eq :
    charges 16 priced6 (4,0,0,false,false,2,1) = profile4000_21 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 2 1 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_22 : Batch ColdJoin.Key := [
  ((0,0,0),8398409013270210200350770867925585124488766578213871462538580370456557024405112125215604879557903575384858624),
  ((2,0,0),22085169678831358865950668392095786115453300001041840851406181548003805931373341518123186816292258472698036224)
]

theorem profile4000_22_eq :
    charges 16 priced6 (4,0,0,false,false,2,2) = profile4000_22 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 2 2 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

def profile4000_23 : Batch ColdJoin.Key := [
  ((0,0,0),4199204506635105100175385433962792562244383289106935731269290185228278512202556062607802439778951787692429312),
  ((2,0,0),11042584839415679432975334196047893057726650000520920425703090774001902965686670759061593408146129236349018112)
]

theorem profile4000_23_eq :
    charges 16 priced6 (4,0,0,false,false,2,3) = profile4000_23 := by
  refine Rates.quoted fees4000 16 4 0 0 false false 2 3 _ _
    Selection.selected400_0_eq ?_
  decide +kernel

noncomputable def group4000 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile4000_00_eq
  let b := put b _ _ profile4000_10_eq
  let b := put b _ _ profile4000_11_eq
  let b := put b _ _ profile4000_13_eq
  let b := put b _ _ profile4000_20_eq
  let b := put b _ _ profile4000_21_eq
  let b := put b _ _ profile4000_22_eq
  let b := put b _ _ profile4000_23_eq
  b

end RetainPacked2752.ColdClip.Input6
