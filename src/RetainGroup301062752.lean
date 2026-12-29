import RetainSelected30162752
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

noncomputable def fees3010 : Rates priced6 :=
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

def profile3010_00 : Batch ColdJoin.Key := [
  ((0,0,2),4810303743426488709098920897731223787868588116129264031715418847294681528031046769722579540850156271058020352),
  ((2,0,2),10559048381521217677806991005329205219227555886015320590786364142226268883627847192183018258672490701679119360)
]

theorem profile3010_00_eq :
    charges 16 priced6 (3,0,1,false,false,0,0) = profile3010_00 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 0 0 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_10 : Batch ColdJoin.Key := [
  ((0,0,1),9620607486852977418197841795462447575737176232258528063430837694589363056062093539445159081700312542116040704),
  ((2,0,1),21118096763042435355613982010658410438455111772030641181572728284452537767255694384366036517344981403358238720)
]

theorem profile3010_10_eq :
    charges 16 priced6 (3,0,1,false,false,1,0) = profile3010_10 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 1 0 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_11 : Batch ColdJoin.Key := [
  ((0,0,1),19241214973705954836395683590924895151474352464517056126861675389178726112124187078890318163400625084232081408),
  ((2,0,1),42236193526084870711227964021316820876910223544061282363145456568905075534511388768732073034689962806716477440)
]

theorem profile3010_11_eq :
    charges 16 priced6 (3,0,1,false,false,1,1) = profile3010_11 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 1 1 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_13 : Batch ColdJoin.Key := [
  ((0,0,1),38482429947411909672791367181849790302948704929034112253723350778357452224248374157780636326801250168464162816),
  ((2,0,1),84472387052169741422455928042633641753820447088122564726290913137810151069022777537464146069379925613432954880)
]

theorem profile3010_13_eq :
    charges 16 priced6 (3,0,1,false,false,1,3) = profile3010_13 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 1 3 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_20 : Batch ColdJoin.Key := [
  ((0,0,0),19241214973705954836395683590924895151474352464517056126861675389178726112124187078890318163400625084232081408),
  ((2,0,0),42236193526084870711227964021316820876910223544061282363145456568905075534511388768732073034689962806716477440)
]

theorem profile3010_20_eq :
    charges 16 priced6 (3,0,1,false,false,2,0) = profile3010_20 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 2 0 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_21 : Batch ColdJoin.Key := [
  ((0,0,0),38482429947411909672791367181849790302948704929034112253723350778357452224248374157780636326801250168464162816),
  ((2,0,0),84472387052169741422455928042633641753820447088122564726290913137810151069022777537464146069379925613432954880)
]

theorem profile3010_21_eq :
    charges 16 priced6 (3,0,1,false,false,2,1) = profile3010_21 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 2 1 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_22 : Batch ColdJoin.Key := [
  ((0,0,0),153929719789647638691165468727399161211794819716136449014893403113429808896993496631122545307205000673856651264),
  ((2,0,0),337889548208678965689823712170534567015281788352490258905163652551240604276091110149856584277519702453731819520)
]

theorem profile3010_22_eq :
    charges 16 priced6 (3,0,1,false,false,2,2) = profile3010_22 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 2 2 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

def profile3010_23 : Batch ColdJoin.Key := [
  ((0,0,0),76964859894823819345582734363699580605897409858068224507446701556714904448496748315561272653602500336928325632),
  ((2,0,0),168944774104339482844911856085267283507640894176245129452581826275620302138045555074928292138759851226865909760)
]

theorem profile3010_23_eq :
    charges 16 priced6 (3,0,1,false,false,2,3) = profile3010_23 := by
  refine Rates.quoted fees3010 16 3 0 1 false false 2 3 _ _
    Selection.selected301_0_eq ?_
  decide +kernel

noncomputable def group3010 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile3010_00_eq
  let b := put b _ _ profile3010_10_eq
  let b := put b _ _ profile3010_11_eq
  let b := put b _ _ profile3010_13_eq
  let b := put b _ _ profile3010_20_eq
  let b := put b _ _ profile3010_21_eq
  let b := put b _ _ profile3010_22_eq
  let b := put b _ _ profile3010_23_eq
  b

end RetainPacked2752.ColdClip.Input6
