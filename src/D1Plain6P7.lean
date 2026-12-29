import Mathlib.Tactic.Eval
import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide.D1Plain6P7
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def unit := 2^62 * ones 104 3
def full := ones 104 6129
def prefixOnes (count : Nat) := Nat.shiftRight full ((6129-count)*104)
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes ((2043-r)*3) * (2^64-1))) z

def bank0 := (rates 312 2043 6 7 12 0 <<< 0) +
    (rates 312 2043 6 7 28 0 <<< 104) +
    (rates 312 2043 6 7 16 0 <<< 208)
def mask0_0 := plane 104 6129 64 bank0 0
def mask0_1 := plane 104 6129 64 bank0 1
def mask0_2 := plane 104 6129 64 bank0 2
def mask0_3 := plane 104 6129 64 bank0 3
def mask0_4 := plane 104 6129 64 bank0 4
def multiply0 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask0_0) 0)) (Nat.shiftLeft (Nat.land v mask0_1) 1)) (Nat.shiftLeft (Nat.land v mask0_2) 2)) (Nat.shiftLeft (Nat.land v mask0_3) 3)) (Nat.shiftLeft (Nat.land v mask0_4) 4)
theorem multiply0Eq (v : Nat) : multiply0 v =
    product 104 6129 64 bank0 v 0 5 := rfl

def bank1 := (rates 312 2043 6 7 12 1 <<< 0) +
    (rates 312 2043 6 7 28 1 <<< 104) +
    (rates 312 2043 6 7 16 1 <<< 208)
def mask1_0 := plane 104 6129 64 bank1 0
def mask1_1 := plane 104 6129 64 bank1 1
def mask1_2 := plane 104 6129 64 bank1 2
def mask1_3 := plane 104 6129 64 bank1 3
def mask1_4 := plane 104 6129 64 bank1 4
def mask1_5 := plane 104 6129 64 bank1 5
def multiply1 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask1_0) 0)) (Nat.shiftLeft (Nat.land v mask1_1) 1)) (Nat.shiftLeft (Nat.land v mask1_2) 2)) (Nat.shiftLeft (Nat.land v mask1_3) 3)) (Nat.shiftLeft (Nat.land v mask1_4) 4)) (Nat.shiftLeft (Nat.land v mask1_5) 5)
theorem multiply1Eq (v : Nat) : multiply1 v =
    product 104 6129 64 bank1 v 0 6 := rfl

def bank2 := (rates 312 2043 6 7 12 2 <<< 0) +
    (rates 312 2043 6 7 28 2 <<< 104) +
    (rates 312 2043 6 7 16 2 <<< 208)
def mask2_0 := plane 104 6129 64 bank2 0
def mask2_1 := plane 104 6129 64 bank2 1
def mask2_2 := plane 104 6129 64 bank2 2
def mask2_3 := plane 104 6129 64 bank2 3
def mask2_4 := plane 104 6129 64 bank2 4
def mask2_5 := plane 104 6129 64 bank2 5
def mask2_6 := plane 104 6129 64 bank2 6
def multiply2 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask2_0) 0)) (Nat.shiftLeft (Nat.land v mask2_1) 1)) (Nat.shiftLeft (Nat.land v mask2_2) 2)) (Nat.shiftLeft (Nat.land v mask2_3) 3)) (Nat.shiftLeft (Nat.land v mask2_4) 4)) (Nat.shiftLeft (Nat.land v mask2_5) 5)) (Nat.shiftLeft (Nat.land v mask2_6) 6)
theorem multiply2Eq (v : Nat) : multiply2 v =
    product 104 6129 64 bank2 v 0 7 := rfl

def bank3 := (rates 312 2043 6 7 12 3 <<< 0) +
    (rates 312 2043 6 7 28 3 <<< 104) +
    (rates 312 2043 6 7 16 3 <<< 208)
def mask3_0 := plane 104 6129 64 bank3 0
def mask3_1 := plane 104 6129 64 bank3 1
def mask3_2 := plane 104 6129 64 bank3 2
def mask3_3 := plane 104 6129 64 bank3 3
def mask3_4 := plane 104 6129 64 bank3 4
def mask3_5 := plane 104 6129 64 bank3 5
def mask3_6 := plane 104 6129 64 bank3 6
def mask3_7 := plane 104 6129 64 bank3 7
def multiply3 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask3_0) 0)) (Nat.shiftLeft (Nat.land v mask3_1) 1)) (Nat.shiftLeft (Nat.land v mask3_2) 2)) (Nat.shiftLeft (Nat.land v mask3_3) 3)) (Nat.shiftLeft (Nat.land v mask3_4) 4)) (Nat.shiftLeft (Nat.land v mask3_5) 5)) (Nat.shiftLeft (Nat.land v mask3_6) 6)) (Nat.shiftLeft (Nat.land v mask3_7) 7)
theorem multiply3Eq (v : Nat) : multiply3 v =
    product 104 6129 64 bank3 v 0 8 := rfl

def bank4 := (rates 312 2043 6 7 12 4 <<< 0) +
    (rates 312 2043 6 7 28 4 <<< 104) +
    (rates 312 2043 6 7 16 4 <<< 208)
def mask4_0 := plane 104 6129 64 bank4 0
def mask4_1 := plane 104 6129 64 bank4 1
def mask4_2 := plane 104 6129 64 bank4 2
def mask4_3 := plane 104 6129 64 bank4 3
def mask4_4 := plane 104 6129 64 bank4 4
def mask4_5 := plane 104 6129 64 bank4 5
def mask4_6 := plane 104 6129 64 bank4 6
def mask4_7 := plane 104 6129 64 bank4 7
def mask4_8 := plane 104 6129 64 bank4 8
def multiply4 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask4_0) 0)) (Nat.shiftLeft (Nat.land v mask4_1) 1)) (Nat.shiftLeft (Nat.land v mask4_2) 2)) (Nat.shiftLeft (Nat.land v mask4_3) 3)) (Nat.shiftLeft (Nat.land v mask4_4) 4)) (Nat.shiftLeft (Nat.land v mask4_5) 5)) (Nat.shiftLeft (Nat.land v mask4_6) 6)) (Nat.shiftLeft (Nat.land v mask4_7) 7)) (Nat.shiftLeft (Nat.land v mask4_8) 8)
theorem multiply4Eq (v : Nat) : multiply4 v =
    product 104 6129 64 bank4 v 0 9 := rfl

def bank5 := (rates 312 2043 6 7 12 5 <<< 0) +
    (rates 312 2043 6 7 28 5 <<< 104) +
    (rates 312 2043 6 7 16 5 <<< 208)
def mask5_0 := plane 104 6129 64 bank5 0
def mask5_1 := plane 104 6129 64 bank5 1
def mask5_2 := plane 104 6129 64 bank5 2
def mask5_3 := plane 104 6129 64 bank5 3
def mask5_4 := plane 104 6129 64 bank5 4
def mask5_5 := plane 104 6129 64 bank5 5
def mask5_6 := plane 104 6129 64 bank5 6
def mask5_7 := plane 104 6129 64 bank5 7
def mask5_8 := plane 104 6129 64 bank5 8
def mask5_9 := plane 104 6129 64 bank5 9
def multiply5 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask5_0) 0)) (Nat.shiftLeft (Nat.land v mask5_1) 1)) (Nat.shiftLeft (Nat.land v mask5_2) 2)) (Nat.shiftLeft (Nat.land v mask5_3) 3)) (Nat.shiftLeft (Nat.land v mask5_4) 4)) (Nat.shiftLeft (Nat.land v mask5_5) 5)) (Nat.shiftLeft (Nat.land v mask5_6) 6)) (Nat.shiftLeft (Nat.land v mask5_7) 7)) (Nat.shiftLeft (Nat.land v mask5_8) 8)) (Nat.shiftLeft (Nat.land v mask5_9) 9)
theorem multiply5Eq (v : Nat) : multiply5 v =
    product 104 6129 64 bank5 v 0 10 := rfl

def bank6 := (rates 312 2043 6 7 12 6 <<< 0) +
    (rates 312 2043 6 7 28 6 <<< 104) +
    (rates 312 2043 6 7 16 6 <<< 208)
def mask6_0 := plane 104 6129 64 bank6 0
def mask6_1 := plane 104 6129 64 bank6 1
def mask6_2 := plane 104 6129 64 bank6 2
def mask6_3 := plane 104 6129 64 bank6 3
def mask6_4 := plane 104 6129 64 bank6 4
def mask6_5 := plane 104 6129 64 bank6 5
def mask6_6 := plane 104 6129 64 bank6 6
def mask6_7 := plane 104 6129 64 bank6 7
def mask6_8 := plane 104 6129 64 bank6 8
def mask6_9 := plane 104 6129 64 bank6 9
def mask6_10 := plane 104 6129 64 bank6 10
def multiply6 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask6_0) 0)) (Nat.shiftLeft (Nat.land v mask6_1) 1)) (Nat.shiftLeft (Nat.land v mask6_2) 2)) (Nat.shiftLeft (Nat.land v mask6_3) 3)) (Nat.shiftLeft (Nat.land v mask6_4) 4)) (Nat.shiftLeft (Nat.land v mask6_5) 5)) (Nat.shiftLeft (Nat.land v mask6_6) 6)) (Nat.shiftLeft (Nat.land v mask6_7) 7)) (Nat.shiftLeft (Nat.land v mask6_8) 8)) (Nat.shiftLeft (Nat.land v mask6_9) 9)) (Nat.shiftLeft (Nat.land v mask6_10) 10)
theorem multiply6Eq (v : Nat) : multiply6 v =
    product 104 6129 64 bank6 v 0 11 := rfl

def bank7 := (rates 312 2043 6 7 12 7 <<< 0) +
    (rates 312 2043 6 7 28 7 <<< 104) +
    (rates 312 2043 6 7 16 7 <<< 208)
def mask7_1 := plane 104 6129 64 bank7 1
def mask7_2 := plane 104 6129 64 bank7 2
def mask7_3 := plane 104 6129 64 bank7 3
def mask7_4 := plane 104 6129 64 bank7 4
def mask7_5 := plane 104 6129 64 bank7 5
def mask7_6 := plane 104 6129 64 bank7 6
def mask7_7 := plane 104 6129 64 bank7 7
def mask7_8 := plane 104 6129 64 bank7 8
def mask7_9 := plane 104 6129 64 bank7 9
def mask7_10 := plane 104 6129 64 bank7 10
def mask7_11 := plane 104 6129 64 bank7 11
def multiply7 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask7_1) 1)) (Nat.shiftLeft (Nat.land v mask7_2) 2)) (Nat.shiftLeft (Nat.land v mask7_3) 3)) (Nat.shiftLeft (Nat.land v mask7_4) 4)) (Nat.shiftLeft (Nat.land v mask7_5) 5)) (Nat.shiftLeft (Nat.land v mask7_6) 6)) (Nat.shiftLeft (Nat.land v mask7_7) 7)) (Nat.shiftLeft (Nat.land v mask7_8) 8)) (Nat.shiftLeft (Nat.land v mask7_9) 9)) (Nat.shiftLeft (Nat.land v mask7_10) 10)) (Nat.shiftLeft (Nat.land v mask7_11) 11)
theorem multiply7Eq (v : Nat) : multiply7 v =
    product 104 6129 64 bank7 v 1 11 := rfl

def bank8 := (rates 312 2043 6 7 12 8 <<< 0) +
    (rates 312 2043 6 7 28 8 <<< 104) +
    (rates 312 2043 6 7 16 8 <<< 208)
def mask8_2 := plane 104 6129 64 bank8 2
def mask8_3 := plane 104 6129 64 bank8 3
def mask8_4 := plane 104 6129 64 bank8 4
def mask8_5 := plane 104 6129 64 bank8 5
def mask8_6 := plane 104 6129 64 bank8 6
def mask8_7 := plane 104 6129 64 bank8 7
def mask8_8 := plane 104 6129 64 bank8 8
def mask8_9 := plane 104 6129 64 bank8 9
def mask8_10 := plane 104 6129 64 bank8 10
def mask8_11 := plane 104 6129 64 bank8 11
def mask8_12 := plane 104 6129 64 bank8 12
def multiply8 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask8_2) 2)) (Nat.shiftLeft (Nat.land v mask8_3) 3)) (Nat.shiftLeft (Nat.land v mask8_4) 4)) (Nat.shiftLeft (Nat.land v mask8_5) 5)) (Nat.shiftLeft (Nat.land v mask8_6) 6)) (Nat.shiftLeft (Nat.land v mask8_7) 7)) (Nat.shiftLeft (Nat.land v mask8_8) 8)) (Nat.shiftLeft (Nat.land v mask8_9) 9)) (Nat.shiftLeft (Nat.land v mask8_10) 10)) (Nat.shiftLeft (Nat.land v mask8_11) 11)) (Nat.shiftLeft (Nat.land v mask8_12) 12)
theorem multiply8Eq (v : Nat) : multiply8 v =
    product 104 6129 64 bank8 v 2 11 := rfl

def bank9 := (rates 312 2043 6 7 12 9 <<< 0) +
    (rates 312 2043 6 7 28 9 <<< 104) +
    (rates 312 2043 6 7 16 9 <<< 208)
def mask9_3 := plane 104 6129 64 bank9 3
def mask9_4 := plane 104 6129 64 bank9 4
def mask9_5 := plane 104 6129 64 bank9 5
def mask9_6 := plane 104 6129 64 bank9 6
def mask9_7 := plane 104 6129 64 bank9 7
def mask9_8 := plane 104 6129 64 bank9 8
def mask9_9 := plane 104 6129 64 bank9 9
def mask9_10 := plane 104 6129 64 bank9 10
def mask9_11 := plane 104 6129 64 bank9 11
def mask9_12 := plane 104 6129 64 bank9 12
def mask9_13 := plane 104 6129 64 bank9 13
def multiply9 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask9_3) 3)) (Nat.shiftLeft (Nat.land v mask9_4) 4)) (Nat.shiftLeft (Nat.land v mask9_5) 5)) (Nat.shiftLeft (Nat.land v mask9_6) 6)) (Nat.shiftLeft (Nat.land v mask9_7) 7)) (Nat.shiftLeft (Nat.land v mask9_8) 8)) (Nat.shiftLeft (Nat.land v mask9_9) 9)) (Nat.shiftLeft (Nat.land v mask9_10) 10)) (Nat.shiftLeft (Nat.land v mask9_11) 11)) (Nat.shiftLeft (Nat.land v mask9_12) 12)) (Nat.shiftLeft (Nat.land v mask9_13) 13)
theorem multiply9Eq (v : Nat) : multiply9 v =
    product 104 6129 64 bank9 v 3 11 := rfl

def bank10 := (rates 312 2043 6 7 12 10 <<< 0) +
    (rates 312 2043 6 7 28 10 <<< 104) +
    (rates 312 2043 6 7 16 10 <<< 208)
def mask10_4 := plane 104 6129 64 bank10 4
def mask10_5 := plane 104 6129 64 bank10 5
def mask10_6 := plane 104 6129 64 bank10 6
def mask10_7 := plane 104 6129 64 bank10 7
def mask10_8 := plane 104 6129 64 bank10 8
def mask10_9 := plane 104 6129 64 bank10 9
def mask10_10 := plane 104 6129 64 bank10 10
def mask10_11 := plane 104 6129 64 bank10 11
def mask10_12 := plane 104 6129 64 bank10 12
def mask10_13 := plane 104 6129 64 bank10 13
def mask10_14 := plane 104 6129 64 bank10 14
def multiply10 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask10_4) 4)) (Nat.shiftLeft (Nat.land v mask10_5) 5)) (Nat.shiftLeft (Nat.land v mask10_6) 6)) (Nat.shiftLeft (Nat.land v mask10_7) 7)) (Nat.shiftLeft (Nat.land v mask10_8) 8)) (Nat.shiftLeft (Nat.land v mask10_9) 9)) (Nat.shiftLeft (Nat.land v mask10_10) 10)) (Nat.shiftLeft (Nat.land v mask10_11) 11)) (Nat.shiftLeft (Nat.land v mask10_12) 12)) (Nat.shiftLeft (Nat.land v mask10_13) 13)) (Nat.shiftLeft (Nat.land v mask10_14) 14)
theorem multiply10Eq (v : Nat) : multiply10 v =
    product 104 6129 64 bank10 v 4 11 := rfl

def weighted (v : Nat) : Nat → Nat
  | 0 => multiply0 v
  | 1 => multiply1 v
  | 2 => multiply2 v
  | 3 => multiply3 v
  | 4 => multiply4 v
  | 5 => multiply5 v
  | 6 => multiply6 v
  | 7 => multiply7 v
  | 8 => multiply8 v
  | 9 => multiply9 v
  | 10 => multiply10 v
  | _ => 0

def allow (v : Nat) : Nat → Nat
  | 0 => Nat.land v (ones 312 2043 * 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652095)
  | 1 => Nat.land v (ones 312 2043 * 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652095)
  | 2 => Nat.land v (ones 312 2043 * 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652095)
  | _ => v

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  let a := base j (b / radius b / 2) 7
  let den := a.2 * 2048 * 7
  let f := ((a.1 <<< 29)+a.2-1)/a.2
  let g := ((1000*a.1 <<< 29)+den-1)/den
  let z := Nat.add (Nat.mul f v) (Nat.mul g (weighted v j))
  let o := prefixOnes ((2043-b)*3)
  allow (Nat.land (Nat.shiftRight (Nat.add z (o * (2^29-1))) 29)
    (o * (2^74-1))) j


namespace Left
def runSide := segment cost fits unit 312 5
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1693, 1515, 1377, 1261, 1158, 1065, 980, 901, 826, 755, 688, 624, 562, 503, 446, 391, 337, 285, 234, 185, 137, 90, 44, 0] 2042 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1693 2042 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1515 1693 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1377 1515 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1261 1377 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1158 1261 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1065 1158 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 980 1065 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 901 980 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 826 901 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 755 826 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 688 755 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 624 688 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 562 624 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 503 562 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 446 503 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 391 446 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 337 391 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 285 337 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 234 285 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 185 234 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 137 185 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 90 137 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 44 90 z22 = z23 := by decide +kernel
def z24 := samples.getD 23 emptyFrame
theorem check23 : runSide 0 44 z23 = z24 := by decide +kernel
def result := z24
theorem chain : Chain runSide 2042 emptyFrame result := by
  refine .step (by decide) check0 ?_
  refine .step (by decide) check1 ?_
  refine .step (by decide) check2 ?_
  refine .step (by decide) check3 ?_
  refine .step (by decide) check4 ?_
  refine .step (by decide) check5 ?_
  refine .step (by decide) check6 ?_
  refine .step (by decide) check7 ?_
  refine .step (by decide) check8 ?_
  refine .step (by decide) check9 ?_
  refine .step (by decide) check10 ?_
  refine .step (by decide) check11 ?_
  refine .step (by decide) check12 ?_
  refine .step (by decide) check13 ?_
  refine .step (by decide) check14 ?_
  refine .step (by decide) check15 ?_
  refine .step (by decide) check16 ?_
  refine .step (by decide) check17 ?_
  refine .step (by decide) check18 ?_
  refine .step (by decide) check19 ?_
  refine .step (by decide) check20 ?_
  refine .step (by decide) check21 ?_
  refine .step (by decide) check22 ?_
  refine .step (by decide) check23 ?_
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 312 5 result
#print axioms chain
#print axioms ok
end Left


namespace Right
def runSide := segment cost fits unit 312 6
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1715, 1546, 1416, 1306, 1209, 1121, 1040, 965, 894, 827, 763, 702, 644, 588, 534, 482, 431, 382, 334, 287, 241, 197, 154, 111, 69, 28, 0] 2042 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1715 2042 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1546 1715 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1416 1546 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1306 1416 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1209 1306 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1121 1209 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 1040 1121 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 965 1040 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 894 965 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 827 894 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 763 827 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 702 763 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 644 702 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 588 644 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 534 588 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 482 534 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 431 482 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 382 431 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 334 382 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 287 334 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 241 287 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 197 241 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 154 197 z22 = z23 := by decide +kernel
def z24 := samples.getD 23 emptyFrame
theorem check23 : runSide 111 154 z23 = z24 := by decide +kernel
def z25 := samples.getD 24 emptyFrame
theorem check24 : runSide 69 111 z24 = z25 := by decide +kernel
def z26 := samples.getD 25 emptyFrame
theorem check25 : runSide 28 69 z25 = z26 := by decide +kernel
def z27 := samples.getD 26 emptyFrame
theorem check26 : runSide 0 28 z26 = z27 := by decide +kernel
def result := z27
theorem chain : Chain runSide 2042 emptyFrame result := by
  refine .step (by decide) check0 ?_
  refine .step (by decide) check1 ?_
  refine .step (by decide) check2 ?_
  refine .step (by decide) check3 ?_
  refine .step (by decide) check4 ?_
  refine .step (by decide) check5 ?_
  refine .step (by decide) check6 ?_
  refine .step (by decide) check7 ?_
  refine .step (by decide) check8 ?_
  refine .step (by decide) check9 ?_
  refine .step (by decide) check10 ?_
  refine .step (by decide) check11 ?_
  refine .step (by decide) check12 ?_
  refine .step (by decide) check13 ?_
  refine .step (by decide) check14 ?_
  refine .step (by decide) check15 ?_
  refine .step (by decide) check16 ?_
  refine .step (by decide) check17 ?_
  refine .step (by decide) check18 ?_
  refine .step (by decide) check19 ?_
  refine .step (by decide) check20 ?_
  refine .step (by decide) check21 ?_
  refine .step (by decide) check22 ?_
  refine .step (by decide) check23 ?_
  refine .step (by decide) check24 ?_
  refine .step (by decide) check25 ?_
  refine .step (by decide) check26 ?_
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 312 6 result
#print axioms chain
#print axioms ok
end Right

def totals : List Nat := [
  pairedTotal 104 3 2043 0 Left.values.1 Right.values.1,
  pairedTotal 104 3 2043 0 Left.values.2 Right.values.2,
  pairedTotal 104 3 2043 1 Left.values.1 Right.values.1,
  pairedTotal 104 3 2043 1 Left.values.2 Right.values.2,
  pairedTotal 104 3 2043 2 Left.values.1 Right.values.1,
  pairedTotal 104 3 2043 2 Left.values.2 Right.values.2]
def output : List Nat := [2936296862017472773000802832, 1023949110228675486985897959, 7525633342629803087017093253363, 3165272229341681327648338213245, 23992232334269640383988227782, 8646162652067551018955669789]
theorem calculated : totals = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.D1Plain6P7
