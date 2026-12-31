import ImageStreamCodec2752
import Uniform2752InteriorBandTransport

namespace Uniform2752InteriorBandTransportCheck
open Uniform2752InteriorBandTransport

set_option maxHeartbeats 120000000
set_option maxRecDepth 100000

private def reshape (w : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | h + 1, xs => xs.take w :: reshape w h (xs.drop w)

private def matrix (h w k : Nat) (s : String) : List (List Nat) :=
  reshape w h (Alias29.Streams.decode s (List.replicate (h * w) k))

def JN : List (List Nat) := (eval% matrix 48 32 2 "5B~%I0sjDh06zd901p5M08kA90{~DB4*>xF0Db^I03HAi00sa803ZNZKUe@*KL7w+4<G<gKLP#%sQ`d507yR|j{$xGKrtWyNDZ$5K%)SF002xsATt2IM1M#Pu>e3wjlTf^AOHaUx&Xkh06?PvfB*nYKOoNlUOYcY4YL410KUor03cfceYya^uK+-Ne^Y8qKOoNlE<8U#4YdG30A9)g03cfcJ-PtEuK+-Ne^dZSKOoNl7Cb*V4YvS504~Y_03cfc9l8L(uK+-Ne_Q~G22cPBC=Wypxd1=_7RmttAX@+pt^mLwT>u1pKdk`(uK+;J0Kgy(00p`Lz<fV-f2{z3GI6y4Ks)iX06>WcfUf~Si3ako06>cg0IdMPD81zXKr)Y=0KiB9p$Y(40F4MhXn%Y^k_SL&zkENE20&>4d_R%}KxsdGKX3nOe|$f0zbHQ")
def LN : List (List (List Nat)) := [[[126, 125, 61, 29, 13, 5, 1, 0], [0, 188, 61, 29, 13, 5, 1, 0], [0, 126, 92, 29, 13, 5, 1, 0], [0, 126, 62, 44, 13, 5, 1, 0], [0, 126, 62, 30, 20, 5, 1, 0], [0, 126, 62, 30, 14, 8, 1, 0], [0, 126, 62, 30, 14, 6, 2, 0]], [[62, 123, 59, 27, 11, 3, 0, 0], [0, 154, 59, 27, 11, 3, 0, 0], [0, 124, 74, 27, 11, 3, 0, 0], [0, 124, 60, 34, 11, 3, 0, 0], [0, 124, 60, 28, 14, 3, 0, 0], [0, 124, 60, 28, 12, 4, 0, 0]], [[30, 119, 55, 23, 7, 0, 0, 0], [0, 134, 55, 23, 7, 0, 0, 0], [0, 120, 62, 23, 7, 0, 0, 0], [0, 120, 56, 26, 7, 0, 0, 0], [0, 120, 56, 24, 8, 0, 0, 0]], [[14, 111, 47, 15, 0, 0, 0, 0], [0, 118, 47, 15, 0, 0, 0, 0], [0, 112, 50, 15, 0, 0, 0, 0], [0, 112, 48, 16, 0, 0, 0, 0]], [[6, 95, 31, 0, 0, 0, 0, 0], [0, 98, 31, 0, 0, 0, 0, 0], [0, 96, 32, 0, 0, 0, 0, 0]], [[2, 63, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0]]]
def FN : Fast := ⟨JN, LN⟩
def WN0 : List (List Nat) := (eval% matrix 64 16 1 "0|6%hC@cd4C;%rc16U6LCL{|m10V|pDF7!bCITc2AOkc90v{?RBnKn|KnDN=BnJQlL<ax|BnJQkG!GyH04ppH00$%oG!FnIBo8D5AO`>gBnK!D00<-p00|@q00krm00uM<00=Y>00l%300?9cXa@icOb-AoEDrz-BnLDP03#$1Bm*D^00<-pC=UP)BnJQvBnJQrBnJQsG!Fm`G!Fm@L=ONBWDk4?_y7n15ljyNEi4ZJ5hMpR4*()04<rL12LKHu2Ph8!5+nxz6C?)!4<rWw5Ht?}5;PA04@3_D5@Zj22mb&F{{RT|00;mUOb-AqEDrz{BnL1L")
theorem cN0 : chunkOk FN.joint false 1024 WN0 = true := by decide +kernel
def WN1 : List (List Nat) := (eval% matrix 64 16 1 "1TG;KC;=n`AO`>vBnJQzBnJQ&BnJQ(BnJQ#BnJQ$G!Fn5G!Fn2L=ONLWDk4?{{RU800{p82>$>G{{RU800`^=2ml*Q4*)ML4*(k^2QUu")
theorem cN1 : chunkOk FN.joint false 1088 WN1 = true := by decide +kernel
def WN2 : List (List Nat) := (eval% matrix 64 16 1 "1TP;OC;=n`AO`>!BnJQ&BnJQ-BnJQ<BnJQ)BnJQ*G!FnBG!Fn7L=ONQWDoxU2>$>G{{RU800{p82>$>G{{RS~00;")
theorem cN2 : chunkOk FN.joint false 1152 WN2 = true := by decide +kernel
def WN3 : List (List Nat) := (eval% matrix 64 16 1 "2QMESC;=ZGDE|Nm{{RU800{p82>$>G{{RU800_7M2ml;d4+9@40USUN0Vo|P4+9`5C?GHo")
theorem cN3 : chunkOk FN.joint false 1216 WN3 = true := by decide +kernel
def WN4 : List (List Nat) := (eval% matrix 64 16 1 "4=5cUC@35tC@3HtC@3EtC?pR60W=Q)0YDD{A1@#WC=US~FF+3{2UrjP00{p82>$>G{{RU800{p82>$>Gp#TT")
theorem cN4 : chunkOk FN.joint false 1280 WN4 = true := by decide +kernel
def WN5 : List (List Nat) := (eval% matrix 64 16 1 "2PhpM0Vo_FFaH1t{{RU800{p82>$>G{{RU800_7M2ml#m4*(fN4*(i84*(u84*")
theorem cN5 : chunkOk FN.joint false 1344 WN5 = true := by decide +kernel
def WN6 : List (List Nat) := (eval% matrix 64 16 1 "11J|C0VD$gFDM%%2LKx+2Lcx%0VD$?4<rX512_)=E+hje4*)Jq4}1sz00{p82>$>G{{RU800{p82<!j|02E{o02D+I02MS302nY2")
theorem cN6 : chunkOk FN.joint false 1408 WN6 = true := by decide +kernel
def WN7 : List (List Nat) := (eval% matrix 64 16 1 "11J(90VD$gE+`fx2LKi%2Lciz0VD$?4<rX512_)=EhGad4*)Gp4}1sz00{p82=o9501spj01reD01z|}024G101YGu01YGu01+ey01+q;0V4q<10)Y52OtAD4*)DA11JvwEKCo42lxOe019Le018A801Gq^01h+{00<-p00<-p01PAt01PM(0VDw=10)Y52OtAD4*)A911JvwD@+e)2LJ_R4*&&34*&)<4*&@?4*&xs2LJ;k2LJ~o2LJ~s4*?|sBm*Q5BnKb^I1d0SBm*c9AO`>hG!Hlj00JZj00KY<0v`e<BnJQ{Bo8nL11A6}0U!e;3p4{D3jioA10V|kCoBU")
theorem cN7 : chunkOk FN.joint false 1472 WN7 = true := by decide +kernel
def WN8 : List (List Nat) := (eval% matrix 1 16 1 "11A6|0Vo3kC;%rc0{")
theorem cN8 : chunkOk FN.joint false 1536 WN8 = true := by decide +kernel
theorem lN0 : dominates (FN.lags.getD 0 []) (lagRowsFast 14) = true := by decide +kernel
theorem lN1 : dominates (FN.lags.getD 1 []) (lagRowsFast 15) = true := by decide +kernel
theorem lN2 : dominates (FN.lags.getD 2 []) (lagRowsFast 16) = true := by decide +kernel
theorem lN3 : dominates (FN.lags.getD 3 []) (lagRowsFast 17) = true := by decide +kernel
theorem lN4 : dominates (FN.lags.getD 4 []) (lagRowsFast 18) = true := by decide +kernel
theorem lN5 : dominates (FN.lags.getD 5 []) (lagRowsFast 19) = true := by decide +kernel
theorem certN : Certified FN false := by
  refine ⟨fun z hz r hr => ?_, fun k hk => ?_⟩
  · rw [mem_residues] at hz
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    by_cases h0 : z < 1088
    · exact chunkOk_spec WN0 1024 cN0 z (by omega) (by rw [show WN0.length = 64 from rfl]; omega) r hr
    by_cases h1 : z < 1152
    · exact chunkOk_spec WN1 1088 cN1 z (by omega) (by rw [show WN1.length = 64 from rfl]; omega) r hr
    by_cases h2 : z < 1216
    · exact chunkOk_spec WN2 1152 cN2 z (by omega) (by rw [show WN2.length = 64 from rfl]; omega) r hr
    by_cases h3 : z < 1280
    · exact chunkOk_spec WN3 1216 cN3 z (by omega) (by rw [show WN3.length = 64 from rfl]; omega) r hr
    by_cases h4 : z < 1344
    · exact chunkOk_spec WN4 1280 cN4 z (by omega) (by rw [show WN4.length = 64 from rfl]; omega) r hr
    by_cases h5 : z < 1408
    · exact chunkOk_spec WN5 1344 cN5 z (by omega) (by rw [show WN5.length = 64 from rfl]; omega) r hr
    by_cases h6 : z < 1472
    · exact chunkOk_spec WN6 1408 cN6 z (by omega) (by rw [show WN6.length = 64 from rfl]; omega) r hr
    by_cases h7 : z < 1536
    · exact chunkOk_spec WN7 1472 cN7 z (by omega) (by rw [show WN7.length = 64 from rfl]; omega) r hr
    exact chunkOk_spec WN8 1536 cN8 z (by omega) (by rw [show WN8.length = 1 from rfl]; omega) r hr
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lN0
    · exact lN1
    · exact lN2
    · exact lN3
    · exact lN4
    · exact lN5
theorem valN0 : fast FN false [[316353, 101263, 3, 121632, 82526500300, 13, 146497, 2, 130672314918, 137214365097], [874393242357, 7, 4, 878998, 3, 224114513291, 816850686149, 2, 1091806279135, 938586591586], [976437, 1000398563207, 628656, 5, 535925287456, 9, 633287920698, 163123608888, 13, 10], [15, 82223, 690709568202, 734377, 1004150004957, 2, 994256, 144586432794, 9, 624684270448], [763081052958, 14, 352422, 1082834681208, 6, 271246, 872941858691, 1041250, 5, 842309], [612248531039, 837021234693, 4, 5, 7, 26771974634, 382400, 591251, 4, 774380], [702512086289, 1, 822878, 836719, 217133, 839789, 6, 6, 340374, 10], [223564109917, 4, 154728348154, 12, 8, 763706, 257618, 15, 1007461, 654001], [4, 10, 1053404109722, 451070761459, 323676262197, 655103241765, 201276448402, 574861820150, 782401487942, 10], [428863775114, 12, 501666465533, 15, 60775, 8, 543528, 11, 732995, 168900], [3, 15, 10, 15, 1052275183668, 187445829375, 1048828090529, 13, 190406711545, 1019607362558]] = 819921995208440 := by decide +kernel
theorem valN1 : fast FN false [[178088, 374344436305, 0, 14, 1043592467606, 772825538282, 4, 0, 226128630853, 954080817032], [6, 8, 9, 715483299597, 878733, 1, 285622407349, 40847488409, 384005, 329849925446], [4, 252364, 713229808074, 1063242526785, 1, 6, 88497, 14, 970934775989, 418178], [993327948212, 545209595854, 570920593694, 302569829821, 255059, 927188, 152140, 941631373433, 6, 342639316466], [315105357859, 287843, 460509, 210249404290, 1021859, 7, 13, 744763691879, 410506, 667996], [11, 10, 968337617545, 841891251527, 619612, 141565449453, 7, 2, 570258, 5], [271697, 542342, 313247, 1089077412428, 194678190967, 120641, 932795359865, 8, 2, 175620], [489008778450, 8, 14, 10, 592342247322, 95044296808, 527033447119, 5, 105653, 6], [639642, 454233586242, 934673, 393728917139, 727713, 8, 0, 6, 538909993424, 222888], [676486065077, 752605256346, 4, 728869, 4, 2, 945990572464, 1, 12, 100042924462], [388711, 8, 7597, 763659, 678499, 1, 456897, 383690, 10, 175931]] = 1761348575871560 := by decide +kernel

#print axioms cN0
#print axioms cN1
#print axioms cN2
#print axioms cN3
#print axioms cN4
#print axioms cN5
#print axioms cN6
#print axioms cN7
#print axioms cN8
#print axioms lN0
#print axioms lN1
#print axioms lN2
#print axioms lN3
#print axioms lN4
#print axioms lN5
#print axioms certN
#print axioms valN0
#print axioms valN1

end Uniform2752InteriorBandTransportCheck
