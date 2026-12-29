import RetainSelected02162752
import RetainSample00162752
import RetainPricePack1362752
import RetainPricePack1462752
import RetainPricePack1562752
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

noncomputable def fees0210 : Rates priced6 :=
  (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 93))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 44))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 20))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 12))
          quotePanel45
          quotePanel47)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 28))
          quotePanel49
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 36))
            quotePanel51
            quotePanel53)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 72))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 52))
          quotePanel55
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 60))
            quotePanel57
            quotePanel59))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 77))
          quotePanel61
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 88))
            quotePanel63
            quotePanel64))))
    (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 144))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 109))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 104))
          quotePanel66
          quotePanel67)
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 120))
          quotePanel69
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 125))
            quotePanel70
            quotePanel72)))
      (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 181))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 149))
          quotePanel73
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 176))
            quotePanel75
            quotePanel77))
        (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 224))
          quotePanel79
          (Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < 229))
            quotePanel81
            quotePanel83)))))

def profile0210_10 : Batch ColdJoin.Key := [
  ((0,0,1),8231744391839549237950510584078657021262475664372334481056303037940881909143900326107654439973627816665088),
  ((2,0,1),1027916920486929913502004427586376109054838759712811133398073245689598110343522026082110168722621588570112),
  ((0,1,1),254082643727692303713287209408636263351330322994858772017766539096908290295867257432550294411324175794176),
  ((2,1,1),49374228646975503359916908312816239350084861721350658329885508298529151377540737989836901974392589123584),
  ((0,0,2),6517936199685399312398513903877930716694699044453161449712573914635751885150622904809918821279195147833344),
  ((2,0,2),865978684867349651352284390557626485823775358620388763084092552874533560608670601501508770818791163559936)
]

theorem profile0210_10_eq :
    charges 16 priced6 (0,2,1,false,false,1,0) = profile0210_10 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 1 0 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_20 : Batch ColdJoin.Key := [
  ((0,0,0),16463488783679098475901021168157314042524951328744668962112606075881763818287800652215308879947255633330176),
  ((2,0,0),2055833840973859827004008855172752218109677519425622266796146491379196220687044052164220337445243177140224),
  ((0,1,0),508165287455384607426574418817272526702660645989717544035533078193816580591734514865100588822648351588352),
  ((2,1,0),98748457293951006719833816625632478700169723442701316659771016597058302755081475979673803948785178247168),
  ((0,0,1),25428488704434981043795044812715063964694744468147378204186176634189012602928009936448143668815474864848896),
  ((2,0,1),3310611046087185169973755298950181498148089675469629070156101010378996988771002375740667664536394621517824)
]

theorem profile0210_20_eq :
    charges 16 priced6 (0,2,1,false,false,2,0) = profile0210_20 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 2 0 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_21 : Batch ColdJoin.Key := [
  ((0,0,0),32926977567358196951802042336314628085049902657489337924225212151763527636575601304430617759894511266660352),
  ((2,0,0),4111667681947719654008017710345504436219355038851244533592292982758392441374088104328440674890486354280448),
  ((0,1,0),1016330574910769214853148837634545053405321291979435088071066156387633161183469029730201177645296703176704),
  ((2,1,0),197496914587902013439667633251264957400339446885402633319542033194116605510162951959347607897570356494336),
  ((0,0,1),38728879406379876111993553627613912426183114698243456535236490803768115569249578586079342857459867421368320),
  ((2,0,1),5088616213001036918182182011506943078603311173163289420411869727471179166573016703918899054370752380272640)
]

theorem profile0210_21_eq :
    charges 16 priced6 (0,2,1,false,false,2,1) = profile0210_21 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 2 1 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_30 : Batch ColdJoin.Key := [
  ((0,0,0),75642210018998326925586123635348532992000181694776867017894410878213042871109548126552899390145118868062208),
  ((2,0,0),9778529444879342074485883633570220049297257267396961228288033830017853712649327096956635574870413831831552)
]

theorem profile0210_30_eq :
    charges 16 priced6 (0,2,1,false,false,3,0) = profile0210_30 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 3 0 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_31 : Batch ColdJoin.Key := [
  ((0,0,0),127028224033016481899979175275064634977587614913451134289517096827206266469006213679471909819948073119465472),
  ((2,0,0),16491847131412017305441110094353600263208778179241985016775403073462077803360678098788398600336753938137088)
]

theorem profile0210_31_eq :
    charges 16 priced6 (0,2,1,false,false,3,1) = profile0210_31 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 3 1 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_32 : Batch ColdJoin.Key := [
  ((0,0,0),366474071860285506517159763713252521849532984873988332479003905539685628389890146073744130201525642229678080),
  ((2,0,0),48419328537404845140036111503639343958800677671493411309452623258469625420541389437275718396954729345187840)
]

theorem profile0210_32_eq :
    charges 16 priced6 (0,2,1,false,false,3,2) = profile0210_32 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 3 2 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

def profile0210_33 : Batch ColdJoin.Key := [
  ((0,0,0),231749427940103097160966025847891122937591989389199365732045402628282452741370838184139843021447150348156928),
  ((2,0,0),30340087785395756257079370097393351650171811546850580534327640802382071954146646908887604297285512123645952)
]

theorem profile0210_33_eq :
    charges 16 priced6 (0,2,1,false,false,3,3) = profile0210_33 := by
  refine Rates.quoted fees0210 16 0 2 1 false false 3 3 _ _
    Selection.selected021_0_eq ?_
  decide +kernel

noncomputable def group0210 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0210_10_eq
  let b := put b _ _ profile0210_20_eq
  let b := put b _ _ profile0210_21_eq
  let b := put b _ _ profile0210_30_eq
  let b := put b _ _ profile0210_31_eq
  let b := put b _ _ profile0210_32_eq
  let b := put b _ _ profile0210_33_eq
  b

end RetainPacked2752.ColdClip.Input6
