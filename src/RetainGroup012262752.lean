import RetainSelected01262752
import RetainSample00162752
import RetainPricePack1662752
import RetainPricePack1762752

namespace RetainPacked2752.ColdClip.Input6
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

open RetainBatch2752

noncomputable def fees0122 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 185))
    quotePanel76
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 233))
      quotePanel80
      quotePanel84))

def profile0122_10 : Batch ColdJoin.Key := [
  ((2,0,1),37146084368002061335296305556869887401555946982878799903266246810376002838252368920829177551860520714240),
  ((2,1,1),6662818945115037280052698523993628625123817516297671217724912860830446112334734863846395541248304742400),
  ((2,0,2),38780845171919108965506693792057438114445565725927579289980857174997086502966522327899593833166693990400)
]

theorem profile0122_10_eq :
    charges 16 priced6 (0,1,2,false,true,1,0) = profile0122_10 := by
  refine Rates.quoted fees0122 16 0 1 2 false true 1 0 _ _
    Selection.selected012_2_eq ?_
  decide +kernel

def profile0122_20 : Batch ColdJoin.Key := [
  ((2,0,0),74292168736004122670592611113739774803111893965757599806532493620752005676504737841658355103721041428480),
  ((2,1,0),13325637890230074560105397047987257250247635032595342435449825721660892224669469727692791082496609484800),
  ((2,0,1),142200455835822388564767439058017142604325926724933126519510100013967348923423475424582564754928529571840)
]

theorem profile0122_20_eq :
    charges 16 priced6 (0,1,2,false,true,2,0) = profile0122_20 := by
  refine Rates.quoted fees0122 16 0 1 2 false true 2 0 _ _
    Selection.selected012_2_eq ?_
  decide +kernel

def profile0122_21 : Batch ColdJoin.Key := [
  ((2,0,0),148584337472008245341185222227479549606223787931515199613064987241504011353009475683316710207442082856960),
  ((2,1,0),26651275780460149120210794095974514500495270065190684870899651443321784449338939455385582164993218969600),
  ((2,0,1),224978946525417597833354955700184114480126229840889244768246440084852636417446078473737812700919066787840)
]

theorem profile0122_21_eq :
    charges 16 priced6 (0,1,2,false,true,2,1) = profile0122_21 := by
  refine Rates.quoted fees0122 16 0 1 2 false true 2 1 _ _
    Selection.selected012_2_eq ?_
  decide +kernel

def profile0122_30 : Batch ColdJoin.Key := [
  ((2,0,0),413678442655613118397042981063838817959521443996022188918116971355881049681827812386731883687047342325760)
]

theorem profile0122_30_eq :
    charges 16 priced6 (0,1,2,false,true,3,0) = profile0122_30 := by
  refine Rates.quoted fees0122 16 0 1 2 false true 3 0 _ _
    Selection.selected012_2_eq ?_
  decide +kernel

def profile0122_31 : Batch ColdJoin.Key := [
  ((2,0,0),708512955018771878201726117295977294461991640774090361294686422825597976504853880022609133756218699939840)
]

theorem profile0122_31_eq :
    charges 16 priced6 (0,1,2,false,true,3,1) = profile0122_31 := by
  refine Rates.quoted fees0122 16 0 1 2 false true 3 1 _ _
    Selection.selected012_2_eq ?_
  decide +kernel

noncomputable def group0122 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0122_10_eq
  let b := put b _ _ profile0122_20_eq
  let b := put b _ _ profile0122_21_eq
  let b := put b _ _ profile0122_30_eq
  let b := put b _ _ profile0122_31_eq
  b

end RetainPacked2752.ColdClip.Input6
