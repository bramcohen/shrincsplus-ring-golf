import RetainSelected02262752
import RetainSample00162752
import RetainPricePack1862752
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

noncomputable def fees0221 : Rates priced6 :=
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
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 186))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 154))
          quotePanel115
          quotePanel123)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 234))
          quotePanel130
          quotePanel137))))

def profile0221_10 : Batch ColdJoin.Key := [
  ((0,0,1),213517207787925310367874078469571827925467450514968315587485613109451658217980134396924981547280162112232488960),
  ((2,0,1),11270233419823188646668187062749815143198328438921025722145694356942314813954847650206510264386317841753702400)
]

theorem profile0221_10_eq :
    charges 16 priced6 (0,2,2,true,false,1,0) = profile0221_10 := by
  refine Rates.quoted fees0221 16 0 2 2 true false 1 0 _ _
    Selection.selected022_1_eq ?_
  decide +kernel

def profile0221_20 : Batch ColdJoin.Key := [
  ((0,0,0),427034415575850620735748156939143655850934901029936631174971226218903316435960268793849963094560324224464977920),
  ((2,0,0),22540466839646377293336374125499630286396656877842051444291388713884629627909695300413020528772635683507404800)
]

theorem profile0221_20_eq :
    charges 16 priced6 (0,2,2,true,false,2,0) = profile0221_20 := by
  refine Rates.quoted fees0221 16 0 2 2 true false 2 0 _ _
    Selection.selected022_1_eq ?_
  decide +kernel

def profile0221_21 : Batch ColdJoin.Key := [
  ((0,0,0),854068831151701241471496313878287311701869802059873262349942452437806632871920537587699926189120648448929955840),
  ((2,0,0),45080933679292754586672748250999260572793313755684102888582777427769259255819390600826041057545271367014809600)
]

theorem profile0221_21_eq :
    charges 16 priced6 (0,2,2,true,false,2,1) = profile0221_21 := by
  refine Rates.quoted fees0221 16 0 2 2 true false 2 1 _ _
    Selection.selected022_1_eq ?_
  decide +kernel

noncomputable def group0221 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0221_10_eq
  let b := put b _ _ profile0221_20_eq
  let b := put b _ _ profile0221_21_eq
  b

end RetainPacked2752.ColdClip.Input6
