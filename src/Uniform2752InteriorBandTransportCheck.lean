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

def JN : List (List Nat) := (eval% matrix 48 32 2 "5B~%I0sjDh06zd901p5M0E++)0RsSw01goW0R8}e06qX701f~K00IC20F3}Zi~s?S06+i$ivSRg03-td0R94|0Dy%6W{Lnn1OEYj0fzu$0{{Si0j~f+tpI=k0Ez%W0{;NMhyZ|q01mGJK#Bms$pHWY008~30Kl&RK&}9Q004>rKmvaNUWNdGf&dP>06+k~$^ifZe*k^20Kl&RK&}9Q004>rfC4`NE`$Jpga8h@06+j<$^ifZKL9<i0Kl&RK&}9Q004>rfC3)?7J>kPh5!z_06+jP$^ifZ9{?S%0Kl&RK%M}AkN^RS20{P|iUtAz3c3J502ayt00IvH4Xyyd0tWyDx&S}`3a<cw*Z{x+2LJ`H0KlC9K#c)_tpI?F0|2i8K#2r^u>e4a1^}}FK!pfEwE#eb2>_%3K$HRg*Z@F{3Ba8Iz>5K0lnMZt3P6nrK$8G~mjFPG2SAkoz?A?%jRruM0RWQ#K#c`JnE^nN06>id0Gk1Tj{rc61Hg~~Km")
def LN : List (List (List Nat)) := [[[126, 125, 61, 29, 13, 5, 1, 0], [0, 188, 61, 29, 13, 5, 1, 0], [0, 126, 92, 29, 13, 5, 1, 0], [0, 126, 62, 44, 13, 5, 1, 0], [0, 126, 62, 30, 20, 5, 1, 0], [0, 126, 62, 30, 14, 8, 1, 0], [0, 126, 62, 30, 14, 6, 2, 0]], [[62, 123, 59, 27, 11, 3, 0, 0], [0, 154, 59, 27, 11, 3, 0, 0], [0, 124, 74, 27, 11, 3, 0, 0], [0, 124, 60, 34, 11, 3, 0, 0], [0, 124, 60, 28, 14, 3, 0, 0], [0, 124, 60, 28, 12, 4, 0, 0]], [[30, 119, 55, 23, 7, 0, 0, 0], [0, 134, 55, 23, 7, 0, 0, 0], [0, 120, 62, 23, 7, 0, 0, 0], [0, 120, 56, 26, 7, 0, 0, 0], [0, 120, 56, 24, 8, 0, 0, 0]], [[14, 111, 47, 15, 0, 0, 0, 0], [0, 118, 47, 15, 0, 0, 0, 0], [0, 112, 50, 15, 0, 0, 0, 0], [0, 112, 48, 16, 0, 0, 0, 0]], [[6, 95, 31, 0, 0, 0, 0, 0], [0, 98, 31, 0, 0, 0, 0, 0], [0, 96, 32, 0, 0, 0, 0, 0]], [[2, 63, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0]]]
def FN : Fast := ⟨JN, LN⟩
def WN0 : List (List Nat) := (eval% matrix 64 16 1 "0|6%hD1rb40w@3{fdB-K01yHu04Rh21PLbrDF7!bCITn{fB*!900;sfDkXpb2!H?thX4o!11JF{1c(3#1P3SqB?E*27y<(*D}n$J0tYB7g#Zu<BnKz~BnK!fBm;l|2!Q|)3<xLzBnc=hBn2n|BnE^45C8~-01yBLhyV}(2#Ej?m;eX>42l2{04#z45CRM+EQJ6N2_p<B0V513EF%bj00@Bq5DX0{0V575EF%gi0V4~901yBTga8l#3Wxv@01b%%5S9Q4{{RR85sCm104;(55CRb>ErkFO2_g|F0U{A7Eg}to00@Bq5DXG10U{G9Eg}yn0U{8D01yBYga8l#4~PH|01}A+5Rw20{{RU800{p82mls}01yB!f&dT#7AP)+0oV")
theorem cN0 : chunkOk FN.joint false 1024 WN0 = true := by decide +kernel
def WN1 : List (List Nat) := (eval% matrix 64 16 1 "9xfpkC;=fBC@vuqC;=f7C@vuvC;=fDC@vusC;=fAga8l#7lZ&102GJ-5C9j601%1*2>$>G{{RU800{p82>$>G{{RU800;mZiU1G*FM<FN0vjkVgag<")
theorem cN1 : chunkOk FN.joint false 1088 WN1 = true := by decide +kernel
def WN2 : List (List Nat) := (eval% matrix 64 16 1 "9xopoC;=ZEC@&uuC;=ZAC@&uzC;=ZHC@&uwC;=ZDga8l#9fSZ702zn?5C9yB01&7E2>$>G{{RU800{p82>$>G{{RU800;")
theorem cN2 : chunkOk FN.joint false 1152 WN2 = true := by decide +kernel
def WN3 : List (List Nat) := (eval% matrix 64 16 1 "2QMESC;=ZGD7XL!{{RU800{p82>$>G{{RU800{p82ml<701yKoC;=RY03ZP<9f1H410X0UAcFu9")
theorem cN3 : chunkOk FN.joint false 1216 WN3 = true := by decide +kernel
def WN4 : List (List Nat) := (eval% matrix 64 16 1 "6DS=YC@35tC@3HtC@3EtC@38t0fYb$00D;p5Cb1CC>?<S5CI%7ga8nP00@Qv5U2nM{{RU800{p82>$>G{{RU800{p82m")
theorem cN4 : chunkOk FN.joint false 1280 WN4 = true := by decide +kernel
def WN5 : List (List Nat) := (eval% matrix 64 16 1 "2PhpM0Vo_FFSq~*{{RU800{p82>$>G{{RU800{p82ml$701yBfhyWk}8iW8403L$?AO")
theorem cN5 : chunkOk FN.joint false 1344 WN5 = true := by decide +kernel
def WN6 : List (List Nat) := (eval% matrix 64 16 1 "8z>ha0Vo$AFDM%y0Vo?EFDMrw0Vo$CFDM%!0e}Dmg#Zu$E`k6U02_n=2mlv~00{p82>$>G{{RU800{p82>$>G{{RR86p#QA02GJ-AOIDF01yBeg8(1")
theorem cN6 : chunkOk FN.joint false 1408 WN6 = true := by decide +kernel
def WN7 : List (List Nat) := (eval% matrix 64 16 1 "8z>SX0Von7E+`fu0VozBE+`Tr0Von8E+`fv0e}Dmg#Zu$ErI|T02YJ*2mlh200{p82>$>G{{RR850C&501t=&AOH}A01yBZga9B64I%+34I(Wl5h4L75rF^@2_pe04I?cm5hDSB00e~q5CANK02lxfga8Nt4VC~1{{RR83XlL001AizAOH)501yBUga9B62qOU~2qP>g3?l(341oX;2_yk12qY{h3?u=700e~q5CAKJ02lxaga8Nt2$%o}00oc$5C8>;03ZMcga8l#34{P33<D$qC<7!bC<i0~C<lQ65D6s#C<7%cC<i40fB*!A01yBwf&dr<2PG;f1c3k$hyVx#0wn<`0*3$y2p<9_0Vo0{Dky{i2n8nqDFG({fB+1H00aUj04Rb01Og}kCxQS3")
theorem cN7 : chunkOk FN.joint false 1472 WN7 = true := by decide +kernel
def WN8 : List (List Nat) := (eval% matrix 1 16 1 "11A6|0f7Jn0w@3{f&c^")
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
