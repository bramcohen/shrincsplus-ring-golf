import RetainFirstValue62752
import RetainIndexedFee2752
import RetainShortMenu2752

namespace RetainPacked2752.ColdJoin.First
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

def extraRank : List (PriceCache.Rank × Nat) := [
  ((0,1,1,0,0),0),
  ((0,1,1,0,1),0),
  ((0,1,1,0,2),0),
  ((0,1,1,0,3),0),
  ((0,1,1,0,4),0),
  ((0,1,1,0,5),0),
  ((0,1,1,0,6),0),
  ((0,1,1,0,7),1651307610826758264554474478668208400234509585109961767303795811133747665218127284588432908492637285131154921755755709421985789889209100398600226520),
  ((0,1,1,0,8),0),
  ((0,1,1,0,9),0),
  ((0,1,1,0,10),0),
  ((0,1,1,0,11),1251525399155108515428180645590397318254096178912917733659013026035110465486420795902568051279682470599713987804499597058006574432884597876905926444),
  ((0,1,1,0,12),0),
  ((0,1,1,0,13),0),
  ((0,1,1,0,14),0),
  ((0,1,1,0,15),693421319982156270568944884463121865733779296327167264826939980319570112415821913887591670956822995045251715091605123095563703660446406397340129790),
  ((0,1,1,1,0),0),
  ((0,1,1,1,1),0),
  ((0,1,1,1,2),0),
  ((0,1,1,1,3),0),
  ((0,1,1,1,4),0),
  ((0,1,1,1,5),0),
  ((0,1,1,1,6),0),
  ((0,1,1,1,7),226278083752708623851970571213816269413523949163306422686939769318802458755668643231117682458128184102890690102567783115066883614181199420492399468),
  ((0,1,1,1,8),0),
  ((0,1,1,1,9),0),
  ((0,1,1,1,10),0),
  ((0,1,1,1,11),0),
  ((0,1,1,1,12),0),
  ((0,1,1,1,13),0),
  ((0,1,1,1,14),0),
  ((0,1,1,1,15),972473359568632392998562765026759591993937737620042499242976503177340288951121354895079861118252732822482851448052360076785139046665502137123028117)
]

theorem extraRank_eq :
    PriceCache.Valid (PriceCache.readRank (tables 6)) extraRank := by
  unfold PriceCache.Valid
  decide +kernel

def addrF : PriceCache.Front → Nat
  | (_,_,_,_,_,a,h) => a*(a+1)/2 + h

def addrG : PriceCache.Rear → Nat
  | (_,_,v,_,_,e,j) => (if v=15 then 8 else v/2)*28 + e*(e+1)/2 + j

def addrP : PriceCache.Rank → Nat
  | (_,p,y,j,v) => (p+2*y+j)*16+v

private theorem patch_more :
    PriceCache.patchAt (tables 6) front15 firstRear (firstRank ++ extraRank)
      addrF addrG addrP = tables 6 :=
  PriceCache.patchAt_eq _ _ _ _ _ _ _ front15_eq firstRear_eq (firstRank_eq.append extraRank_eq)

theorem extra3 :
    priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 15 0 6 0 0 0 1 5 = 483200638028339308312426013179032699308762484792657537683557865505436 := by
  rw [← ShortMenu.price_eq 6 5 _ _ _ _ _ _ _ _ _ _ _ (firstMin false), ← patch_more]
  decide +kernel

theorem extra4 :
    priceTables 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 15 0 6 0 1 1 1 5 = 6642744219632787795579841050995919047659293571543927589423100190400975 := by
  rw [← ShortMenu.price_eq 6 5 _ _ _ _ _ _ _ _ _ _ _ (firstMin false), ← patch_more]
  decide +kernel

end RetainPacked2752.ColdJoin.First
