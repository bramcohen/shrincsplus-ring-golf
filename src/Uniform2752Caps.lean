import Uniform2752CapBlock0
import Uniform2752CapBlock1
import Uniform2752CapBlock2
import Uniform2752CapBlock3
import Uniform2752CapBlock4
import Uniform2752CapBlock5

/-! 2,752 version of `Uniform2753Caps`: 36 pair bounds `pT (Fin b) n n (T+1) <= 1023/2^(e+10)`, from the six blocks.
Trees 0 to 2: all eight depths of main's `JoinTails.widths/moduli` (same statements as `pairHT*_d` of main).
Tree 3 (HT3, `Uniform2752TopCaps`): depths 1 to 6 at e = 140 and e = 100 (the root pair is `Uniform2752.Top.pair0`). -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false

theorem pair2752_0_0_41 : pT (Fin 124) 10611 10611 898520 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 124) (n := 10611) (T := 898519) (mn := 628484) (zn := 4068) (f := 347) (e := 41)
    (hb := by decide) (h := cert2752_0_0_41)
theorem pair2752_0_1_41 : pT (Fin 512) 2430 2430 10611 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 512) (n := 2430) (T := 10610) (mn := 27070) (zn := 3809) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_1_41)
theorem pair2752_0_2_41 : pT (Fin 512) 1214 1214 2430 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 512) (n := 1214) (T := 2429) (mn := 13448) (zn := 3529) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_2_41)
theorem pair2752_0_3_41 : pT (Fin 128) 448 448 1214 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 128) (n := 448) (T := 1213) (mn := 24838) (zn := 3429) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_3_41)
theorem pair2752_0_4_41 : pT (Fin 128) 293 293 448 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 128) (n := 293) (T := 447) (mn := 16104) (zn := 3074) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_4_41)
theorem pair2752_0_5_41 : pT (Fin 32) 129 129 293 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 32) (n := 129) (T := 292) (mn := 34157) (zn := 3260) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_5_41)
theorem pair2752_0_6_41 : pT (Fin 16) 74 74 129 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 16) (n := 74) (T := 128) (mn := 39757) (zn := 3357) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_6_41)
theorem pair2752_0_7_41 : pT (Fin 16) 64 64 74 ≤ 1023 / 2 ^ (41 + 10) :=
  modulus_sound (b := 16) (n := 64) (T := 73) (mn := 33866) (zn := 3254) (f := 95) (e := 41)
    (hb := by decide) (h := cert2752_0_7_41)
theorem pair2752_1_0_46 : pT (Fin 78) 9270 9270 1090041 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 78) (n := 9270) (T := 1090040) (mn := 947378) (zn := 4073) (f := 503) (e := 46)
    (hb := by decide) (h := cert2752_1_0_46)
theorem pair2752_1_1_46 : pT (Fin 512) 2283 2283 9270 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 512) (n := 2283) (T := 9269) (mn := 25799) (zn := 3777) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_1_46)
theorem pair2752_1_2_46 : pT (Fin 512) 1185 1185 2283 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 512) (n := 1185) (T := 2282) (mn := 13299) (zn := 3491) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_2_46)
theorem pair2752_1_3_46 : pT (Fin 256) 627 627 1185 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 256) (n := 627) (T := 1184) (mn := 15662) (zn := 3333) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_3_46)
theorem pair2752_1_4_46 : pT (Fin 131) 344 344 627 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 131) (n := 344) (T := 626) (mn := 18775) (zn := 3180) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_4_46)
theorem pair2752_1_5_46 : pT (Fin 32) 140 140 344 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 32) (n := 140) (T := 343) (mn := 37394) (zn := 3319) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_5_46)
theorem pair2752_1_6_46 : pT (Fin 17) 81 81 140 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 17) (n := 81) (T := 139) (mn := 41096) (zn := 3376) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_6_46)
theorem pair2752_1_7_46 : pT (Fin 16) 69 69 81 ≤ 1023 / 2 ^ (46 + 10) :=
  modulus_sound (b := 16) (n := 69) (T := 80) (mn := 36802) (zn := 3309) (f := 95) (e := 46)
    (hb := by decide) (h := cert2752_1_7_46)
theorem pair2752_2_0_52 : pT (Fin 90) 10988 10988 1328199 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 90) (n := 10988) (T := 1328198) (mn := 962171) (zn := 4074) (f := 510) (e := 52)
    (hb := by decide) (h := cert2752_2_0_52)
theorem pair2752_2_1_52 : pT (Fin 512) 2482 2482 10988 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 512) (n := 2482) (T := 10987) (mn := 28464) (zn := 3790) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_1_52)
theorem pair2752_2_2_52 : pT (Fin 512) 1237 1237 2482 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 512) (n := 1237) (T := 2481) (mn := 14102) (zn := 3489) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_2_52)
theorem pair2752_2_3_52 : pT (Fin 128) 458 458 1237 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 128) (n := 458) (T := 1236) (mn := 26211) (zn := 3400) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_3_52)
theorem pair2752_2_4_52 : pT (Fin 120) 293 293 458 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 120) (n := 293) (T := 457) (mn := 17940) (zn := 3044) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_4_52)
theorem pair2752_2_5_52 : pT (Fin 32) 135 135 293 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 32) (n := 135) (T := 292) (mn := 35925) (zn := 3293) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_5_52)
theorem pair2752_2_6_52 : pT (Fin 32) 105 105 135 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 32) (n := 105) (T := 134) (mn := 27161) (zn := 3094) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_6_52)
theorem pair2752_2_7_52 : pT (Fin 8) 64 64 105 ≤ 1023 / 2 ^ (52 + 10) :=
  modulus_sound (b := 8) (n := 64) (T := 104) (mn := 72231) (zn := 3651) (f := 95) (e := 52)
    (hb := by decide) (h := cert2752_2_7_52)
theorem pair2752_3_1_140 : pT (Fin 256) 1492 1492 7183 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 256) (n := 1492) (T := 7182) (mn := 44598) (zn := 3640) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_1_140)
theorem pair2752_3_1_100 : pT (Fin 256) 1490 1490 7183 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 256) (n := 1490) (T := 7182) (mn := 44364) (zn := 3643) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_1_100)
theorem pair2752_3_2_140 : pT (Fin 128) 543 543 1492 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 128) (n := 543) (T := 1491) (mn := 35782) (zn := 3317) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_2_140)
theorem pair2752_3_2_100 : pT (Fin 128) 541 541 1492 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 128) (n := 541) (T := 1491) (mn := 35516) (zn := 3321) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_2_100)
theorem pair2752_3_3_140 : pT (Fin 56) 263 263 543 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 56) (n := 263) (T := 542) (mn := 43242) (zn := 3168) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_3_140)
theorem pair2752_3_3_100 : pT (Fin 56) 261 261 543 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 56) (n := 261) (T := 542) (mn := 42833) (zn := 3170) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_3_100)
theorem pair2752_3_4_140 : pT (Fin 32) 180 180 263 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 32) (n := 180) (T := 262) (mn := 52496) (zn := 3109) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_4_140)
theorem pair2752_3_4_100 : pT (Fin 32) 178 178 263 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 32) (n := 178) (T := 262) (mn := 51925) (zn := 3108) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_4_100)
theorem pair2752_3_5_140 : pT (Fin 16) 144 144 180 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 16) (n := 144) (T := 179) (mn := 82052) (zn := 3312) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_5_140)
theorem pair2752_3_5_100 : pT (Fin 16) 142 142 180 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 16) (n := 142) (T := 179) (mn := 81045) (zn := 3308) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_5_100)
theorem pair2752_3_6_140 : pT (Fin 16) 140 140 144 ≤ 1023 / 2 ^ (140 + 10) :=
  modulus_sound (b := 16) (n := 140) (T := 143) (mn := 78995) (zn := 3257) (f := 55) (e := 140)
    (hb := by decide) (h := cert2752_3_6_140)
theorem pair2752_3_6_100 : pT (Fin 16) 138 138 144 ≤ 1023 / 2 ^ (100 + 10) :=
  modulus_sound (b := 16) (n := 138) (T := 143) (mn := 77992) (zn := 3252) (f := 55) (e := 100)
    (hb := by decide) (h := cert2752_3_6_100)

#print axioms pair2752_0_0_41
#print axioms pair2752_0_1_41
#print axioms pair2752_0_2_41
#print axioms pair2752_0_3_41
#print axioms pair2752_0_4_41
#print axioms pair2752_0_5_41
#print axioms pair2752_0_6_41
#print axioms pair2752_0_7_41
#print axioms pair2752_1_0_46
#print axioms pair2752_1_1_46
#print axioms pair2752_1_2_46
#print axioms pair2752_1_3_46
#print axioms pair2752_1_4_46
#print axioms pair2752_1_5_46
#print axioms pair2752_1_6_46
#print axioms pair2752_1_7_46
#print axioms pair2752_2_0_52
#print axioms pair2752_2_1_52
#print axioms pair2752_2_2_52
#print axioms pair2752_2_3_52
#print axioms pair2752_2_4_52
#print axioms pair2752_2_5_52
#print axioms pair2752_2_6_52
#print axioms pair2752_2_7_52
#print axioms pair2752_3_1_140
#print axioms pair2752_3_1_100
#print axioms pair2752_3_2_140
#print axioms pair2752_3_2_100
#print axioms pair2752_3_3_140
#print axioms pair2752_3_3_100
#print axioms pair2752_3_4_140
#print axioms pair2752_3_4_100
#print axioms pair2752_3_5_140
#print axioms pair2752_3_5_100
#print axioms pair2752_3_6_140
#print axioms pair2752_3_6_100
end ShrincsGolfCandidate.Match.Num.Cap2752
