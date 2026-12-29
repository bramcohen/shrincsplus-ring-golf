import RetainSelected03062752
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

noncomputable def fees0300 : Rates priced6 :=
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

def profile0300_10 : Batch ColdJoin.Key := [
  ((0,0,1),5205005131027482627334959508571082134543125816421966924101617367465153914390579173941371278548849086212096),
  ((2,0,1),1238562013108232478284660900698627762170628914358232907069048446017949917394734492517134081012024738578432),
  ((0,1,1),198523813181713950581827009394853148315763330977234682769426284147496126708357963817646484158196105424896),
  ((2,1,1),100431798135240075497608804067910525710431960854532261519433460471756045153706325344576909703741255270400),
  ((0,0,2),4176285243815037969170167110162102224225659001345185802619445389585797257453763555394994053462627058222080),
  ((2,0,2),1152468758793580122793493542675810950596049358961983873329807757881165346307013793753650930659041182203904)
]

theorem profile0300_10_eq :
    charges 16 priced6 (0,3,0,false,false,1,0) = profile0300_10 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 1 0 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_20 : Batch ColdJoin.Key := [
  ((0,0,0),10410010262054965254669919017142164269086251632843933848203234734930307828781158347882742557097698172424192),
  ((2,0,0),2477124026216464956569321801397255524341257828716465814138096892035899834789468985034268162024049477156864),
  ((0,1,0),397047626363427901163654018789706296631526661954469365538852568294992253416715927635292968316392210849792),
  ((2,1,0),200863596270480150995217608135821051420863921709064523038866920943512090307412650689153819407482510540800),
  ((0,0,1),16253482028490524604073264411602822312498977018177965551482831448833227991764193963159549313434517728198656),
  ((2,0,1),4270958578462557070536409235907597222292876046828911141957748922853007253511048459370591708223136569753600)
]

theorem profile0300_20_eq :
    charges 16 priced6 (0,3,0,false,false,2,0) = profile0300_20 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 2 0 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_21 : Batch ColdJoin.Key := [
  ((0,0,0),20820020524109930509339838034284328538172503265687867696406469469860615657562316695765485114195396344848384),
  ((2,0,0),4954248052432929913138643602794511048682515657432931628276193784071799669578937970068536324048098954313728),
  ((0,1,0),794095252726855802327308037579412593263053323908938731077705136589984506833431855270585936632784421699584),
  ((2,1,0),401727192540960301990435216271642102841727843418129046077733841887024180614825301378307638814965021081600),
  ((0,0,1),24801279502688985292170344954742468590416389474389563267125574750975998656511533257709091917067431718991872),
  ((2,0,1),6661302427307206266851429042778295919967319892063082207220372921931569911806867575078110022356484084236288)
]

theorem profile0300_21_eq :
    charges 16 priced6 (0,3,0,false,false,2,1) = profile0300_21 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 2 1 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_30 : Batch ColdJoin.Key := [
  ((0,0,0),48308787138701946539612389205762880353093272067331118995453544236989722937241721631058221039887562679906304),
  ((2,0,0),12473959278675907790971662772927145086787306751467709074511764659887367628816138662467763110256381550198784)
]

theorem profile0300_30_eq :
    charges 16 priced6 (0,3,0,false,false,3,0) = profile0300_30 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 3 0 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_31 : Batch ColdJoin.Key := [
  ((0,0,0),81206205168819765247272410674599408637023415010729502319226912180598531220449733924896428660171917885001728),
  ((2,0,0),21186689098115999833500546687780493124337749099745937995633279472225846067201818637609379432333184989855744)
]

theorem profile0300_31_eq :
    charges 16 priced6 (0,3,0,false,false,3,1) = profile0300_31 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 3 1 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_32 : Batch ColdJoin.Key := [
  ((0,0,0),235585736260494984419885959412427753607761800634253487328986591687289694614827139578277449668808144075153408),
  ((2,0,0),64026695877256964047620471788547098280946110690228650333165353805646531120234460386303634865730749063626752)
]

theorem profile0300_32_eq :
    charges 16 priced6 (0,3,0,false,false,3,2) = profile0300_32 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 3 2 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

def profile0300_33 : Batch ColdJoin.Key := [
  ((0,0,0),148615606347415747873847715180066580942207158564992215007853648430406676615480988463578751673610486987198464),
  ((2,0,0),39535806857100113520695793610421143238946784151493285473363176597921043940978147567804111009224530752897024)
]

theorem profile0300_33_eq :
    charges 16 priced6 (0,3,0,false,false,3,3) = profile0300_33 := by
  refine Rates.quoted fees0300 16 0 3 0 false false 3 3 _ _
    Selection.selected030_0_eq ?_
  decide +kernel

noncomputable def group0300 : Profile 16 priced6 :=
  let b := empty 16 priced6
  let b := put b _ _ profile0300_10_eq
  let b := put b _ _ profile0300_20_eq
  let b := put b _ _ profile0300_21_eq
  let b := put b _ _ profile0300_30_eq
  let b := put b _ _ profile0300_31_eq
  let b := put b _ _ profile0300_32_eq
  let b := put b _ _ profile0300_33_eq
  b

end RetainPacked2752.ColdClip.Input6
