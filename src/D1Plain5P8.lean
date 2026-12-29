import Mathlib.Tactic.Eval
import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide.D1Plain5P8
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def unit := 2^68 * ones 112 3
def full := ones 112 6132
def prefixOnes (count : Nat) := Nat.shiftRight full ((6132-count)*112)
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes ((2044-r)*3) * (2^70-1))) z

def bank0 := (rates 336 2044 5 7 10 0 <<< 0) +
    (rates 336 2044 5 7 8 0 <<< 112) +
    (rates 336 2044 5 7 28 0 <<< 224)
def mask0_0 := plane 112 6132 70 bank0 0
def mask0_1 := plane 112 6132 70 bank0 1
def mask0_2 := plane 112 6132 70 bank0 2
def mask0_3 := plane 112 6132 70 bank0 3
def mask0_4 := plane 112 6132 70 bank0 4
def multiply0 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask0_0) 0)) (Nat.shiftLeft (Nat.land v mask0_1) 1)) (Nat.shiftLeft (Nat.land v mask0_2) 2)) (Nat.shiftLeft (Nat.land v mask0_3) 3)) (Nat.shiftLeft (Nat.land v mask0_4) 4)
theorem multiply0Eq (v : Nat) : multiply0 v =
    product 112 6132 70 bank0 v 0 5 := rfl

def bank1 := (rates 336 2044 5 7 10 1 <<< 0) +
    (rates 336 2044 5 7 8 1 <<< 112) +
    (rates 336 2044 5 7 28 1 <<< 224)
def mask1_0 := plane 112 6132 70 bank1 0
def mask1_1 := plane 112 6132 70 bank1 1
def mask1_2 := plane 112 6132 70 bank1 2
def mask1_3 := plane 112 6132 70 bank1 3
def mask1_4 := plane 112 6132 70 bank1 4
def mask1_5 := plane 112 6132 70 bank1 5
def multiply1 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask1_0) 0)) (Nat.shiftLeft (Nat.land v mask1_1) 1)) (Nat.shiftLeft (Nat.land v mask1_2) 2)) (Nat.shiftLeft (Nat.land v mask1_3) 3)) (Nat.shiftLeft (Nat.land v mask1_4) 4)) (Nat.shiftLeft (Nat.land v mask1_5) 5)
theorem multiply1Eq (v : Nat) : multiply1 v =
    product 112 6132 70 bank1 v 0 6 := rfl

def bank2 := (rates 336 2044 5 7 10 2 <<< 0) +
    (rates 336 2044 5 7 8 2 <<< 112) +
    (rates 336 2044 5 7 28 2 <<< 224)
def mask2_0 := plane 112 6132 70 bank2 0
def mask2_1 := plane 112 6132 70 bank2 1
def mask2_2 := plane 112 6132 70 bank2 2
def mask2_3 := plane 112 6132 70 bank2 3
def mask2_4 := plane 112 6132 70 bank2 4
def mask2_5 := plane 112 6132 70 bank2 5
def mask2_6 := plane 112 6132 70 bank2 6
def multiply2 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask2_0) 0)) (Nat.shiftLeft (Nat.land v mask2_1) 1)) (Nat.shiftLeft (Nat.land v mask2_2) 2)) (Nat.shiftLeft (Nat.land v mask2_3) 3)) (Nat.shiftLeft (Nat.land v mask2_4) 4)) (Nat.shiftLeft (Nat.land v mask2_5) 5)) (Nat.shiftLeft (Nat.land v mask2_6) 6)
theorem multiply2Eq (v : Nat) : multiply2 v =
    product 112 6132 70 bank2 v 0 7 := rfl

def bank3 := (rates 336 2044 5 7 10 3 <<< 0) +
    (rates 336 2044 5 7 8 3 <<< 112) +
    (rates 336 2044 5 7 28 3 <<< 224)
def mask3_0 := plane 112 6132 70 bank3 0
def mask3_1 := plane 112 6132 70 bank3 1
def mask3_2 := plane 112 6132 70 bank3 2
def mask3_3 := plane 112 6132 70 bank3 3
def mask3_4 := plane 112 6132 70 bank3 4
def mask3_5 := plane 112 6132 70 bank3 5
def mask3_6 := plane 112 6132 70 bank3 6
def mask3_7 := plane 112 6132 70 bank3 7
def multiply3 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask3_0) 0)) (Nat.shiftLeft (Nat.land v mask3_1) 1)) (Nat.shiftLeft (Nat.land v mask3_2) 2)) (Nat.shiftLeft (Nat.land v mask3_3) 3)) (Nat.shiftLeft (Nat.land v mask3_4) 4)) (Nat.shiftLeft (Nat.land v mask3_5) 5)) (Nat.shiftLeft (Nat.land v mask3_6) 6)) (Nat.shiftLeft (Nat.land v mask3_7) 7)
theorem multiply3Eq (v : Nat) : multiply3 v =
    product 112 6132 70 bank3 v 0 8 := rfl

def bank4 := (rates 336 2044 5 7 10 4 <<< 0) +
    (rates 336 2044 5 7 8 4 <<< 112) +
    (rates 336 2044 5 7 28 4 <<< 224)
def mask4_0 := plane 112 6132 70 bank4 0
def mask4_1 := plane 112 6132 70 bank4 1
def mask4_2 := plane 112 6132 70 bank4 2
def mask4_3 := plane 112 6132 70 bank4 3
def mask4_4 := plane 112 6132 70 bank4 4
def mask4_5 := plane 112 6132 70 bank4 5
def mask4_6 := plane 112 6132 70 bank4 6
def mask4_7 := plane 112 6132 70 bank4 7
def mask4_8 := plane 112 6132 70 bank4 8
def multiply4 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask4_0) 0)) (Nat.shiftLeft (Nat.land v mask4_1) 1)) (Nat.shiftLeft (Nat.land v mask4_2) 2)) (Nat.shiftLeft (Nat.land v mask4_3) 3)) (Nat.shiftLeft (Nat.land v mask4_4) 4)) (Nat.shiftLeft (Nat.land v mask4_5) 5)) (Nat.shiftLeft (Nat.land v mask4_6) 6)) (Nat.shiftLeft (Nat.land v mask4_7) 7)) (Nat.shiftLeft (Nat.land v mask4_8) 8)
theorem multiply4Eq (v : Nat) : multiply4 v =
    product 112 6132 70 bank4 v 0 9 := rfl

def bank5 := (rates 336 2044 5 7 10 5 <<< 0) +
    (rates 336 2044 5 7 8 5 <<< 112) +
    (rates 336 2044 5 7 28 5 <<< 224)
def mask5_0 := plane 112 6132 70 bank5 0
def mask5_1 := plane 112 6132 70 bank5 1
def mask5_2 := plane 112 6132 70 bank5 2
def mask5_3 := plane 112 6132 70 bank5 3
def mask5_4 := plane 112 6132 70 bank5 4
def mask5_5 := plane 112 6132 70 bank5 5
def mask5_6 := plane 112 6132 70 bank5 6
def mask5_7 := plane 112 6132 70 bank5 7
def mask5_8 := plane 112 6132 70 bank5 8
def mask5_9 := plane 112 6132 70 bank5 9
def multiply5 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask5_0) 0)) (Nat.shiftLeft (Nat.land v mask5_1) 1)) (Nat.shiftLeft (Nat.land v mask5_2) 2)) (Nat.shiftLeft (Nat.land v mask5_3) 3)) (Nat.shiftLeft (Nat.land v mask5_4) 4)) (Nat.shiftLeft (Nat.land v mask5_5) 5)) (Nat.shiftLeft (Nat.land v mask5_6) 6)) (Nat.shiftLeft (Nat.land v mask5_7) 7)) (Nat.shiftLeft (Nat.land v mask5_8) 8)) (Nat.shiftLeft (Nat.land v mask5_9) 9)
theorem multiply5Eq (v : Nat) : multiply5 v =
    product 112 6132 70 bank5 v 0 10 := rfl

def bank6 := (rates 336 2044 5 7 10 6 <<< 0) +
    (rates 336 2044 5 7 8 6 <<< 112) +
    (rates 336 2044 5 7 28 6 <<< 224)
def mask6_0 := plane 112 6132 70 bank6 0
def mask6_1 := plane 112 6132 70 bank6 1
def mask6_2 := plane 112 6132 70 bank6 2
def mask6_3 := plane 112 6132 70 bank6 3
def mask6_4 := plane 112 6132 70 bank6 4
def mask6_5 := plane 112 6132 70 bank6 5
def mask6_6 := plane 112 6132 70 bank6 6
def mask6_7 := plane 112 6132 70 bank6 7
def mask6_8 := plane 112 6132 70 bank6 8
def mask6_9 := plane 112 6132 70 bank6 9
def mask6_10 := plane 112 6132 70 bank6 10
def multiply6 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask6_0) 0)) (Nat.shiftLeft (Nat.land v mask6_1) 1)) (Nat.shiftLeft (Nat.land v mask6_2) 2)) (Nat.shiftLeft (Nat.land v mask6_3) 3)) (Nat.shiftLeft (Nat.land v mask6_4) 4)) (Nat.shiftLeft (Nat.land v mask6_5) 5)) (Nat.shiftLeft (Nat.land v mask6_6) 6)) (Nat.shiftLeft (Nat.land v mask6_7) 7)) (Nat.shiftLeft (Nat.land v mask6_8) 8)) (Nat.shiftLeft (Nat.land v mask6_9) 9)) (Nat.shiftLeft (Nat.land v mask6_10) 10)
theorem multiply6Eq (v : Nat) : multiply6 v =
    product 112 6132 70 bank6 v 0 11 := rfl

def bank7 := (rates 336 2044 5 7 10 7 <<< 0) +
    (rates 336 2044 5 7 8 7 <<< 112) +
    (rates 336 2044 5 7 28 7 <<< 224)
def mask7_1 := plane 112 6132 70 bank7 1
def mask7_2 := plane 112 6132 70 bank7 2
def mask7_3 := plane 112 6132 70 bank7 3
def mask7_4 := plane 112 6132 70 bank7 4
def mask7_5 := plane 112 6132 70 bank7 5
def mask7_6 := plane 112 6132 70 bank7 6
def mask7_7 := plane 112 6132 70 bank7 7
def mask7_8 := plane 112 6132 70 bank7 8
def mask7_9 := plane 112 6132 70 bank7 9
def mask7_10 := plane 112 6132 70 bank7 10
def mask7_11 := plane 112 6132 70 bank7 11
def multiply7 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask7_1) 1)) (Nat.shiftLeft (Nat.land v mask7_2) 2)) (Nat.shiftLeft (Nat.land v mask7_3) 3)) (Nat.shiftLeft (Nat.land v mask7_4) 4)) (Nat.shiftLeft (Nat.land v mask7_5) 5)) (Nat.shiftLeft (Nat.land v mask7_6) 6)) (Nat.shiftLeft (Nat.land v mask7_7) 7)) (Nat.shiftLeft (Nat.land v mask7_8) 8)) (Nat.shiftLeft (Nat.land v mask7_9) 9)) (Nat.shiftLeft (Nat.land v mask7_10) 10)) (Nat.shiftLeft (Nat.land v mask7_11) 11)
theorem multiply7Eq (v : Nat) : multiply7 v =
    product 112 6132 70 bank7 v 1 11 := rfl

def bank8 := (rates 336 2044 5 7 10 8 <<< 0) +
    (rates 336 2044 5 7 8 8 <<< 112) +
    (rates 336 2044 5 7 28 8 <<< 224)
def mask8_2 := plane 112 6132 70 bank8 2
def mask8_3 := plane 112 6132 70 bank8 3
def mask8_4 := plane 112 6132 70 bank8 4
def mask8_5 := plane 112 6132 70 bank8 5
def mask8_6 := plane 112 6132 70 bank8 6
def mask8_7 := plane 112 6132 70 bank8 7
def mask8_8 := plane 112 6132 70 bank8 8
def mask8_9 := plane 112 6132 70 bank8 9
def mask8_10 := plane 112 6132 70 bank8 10
def mask8_11 := plane 112 6132 70 bank8 11
def mask8_12 := plane 112 6132 70 bank8 12
def multiply8 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask8_2) 2)) (Nat.shiftLeft (Nat.land v mask8_3) 3)) (Nat.shiftLeft (Nat.land v mask8_4) 4)) (Nat.shiftLeft (Nat.land v mask8_5) 5)) (Nat.shiftLeft (Nat.land v mask8_6) 6)) (Nat.shiftLeft (Nat.land v mask8_7) 7)) (Nat.shiftLeft (Nat.land v mask8_8) 8)) (Nat.shiftLeft (Nat.land v mask8_9) 9)) (Nat.shiftLeft (Nat.land v mask8_10) 10)) (Nat.shiftLeft (Nat.land v mask8_11) 11)) (Nat.shiftLeft (Nat.land v mask8_12) 12)
theorem multiply8Eq (v : Nat) : multiply8 v =
    product 112 6132 70 bank8 v 2 11 := rfl

def bank9 := (rates 336 2044 5 7 10 9 <<< 0) +
    (rates 336 2044 5 7 8 9 <<< 112) +
    (rates 336 2044 5 7 28 9 <<< 224)
def mask9_3 := plane 112 6132 70 bank9 3
def mask9_4 := plane 112 6132 70 bank9 4
def mask9_5 := plane 112 6132 70 bank9 5
def mask9_6 := plane 112 6132 70 bank9 6
def mask9_7 := plane 112 6132 70 bank9 7
def mask9_8 := plane 112 6132 70 bank9 8
def mask9_9 := plane 112 6132 70 bank9 9
def mask9_10 := plane 112 6132 70 bank9 10
def mask9_11 := plane 112 6132 70 bank9 11
def mask9_12 := plane 112 6132 70 bank9 12
def mask9_13 := plane 112 6132 70 bank9 13
def multiply9 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask9_3) 3)) (Nat.shiftLeft (Nat.land v mask9_4) 4)) (Nat.shiftLeft (Nat.land v mask9_5) 5)) (Nat.shiftLeft (Nat.land v mask9_6) 6)) (Nat.shiftLeft (Nat.land v mask9_7) 7)) (Nat.shiftLeft (Nat.land v mask9_8) 8)) (Nat.shiftLeft (Nat.land v mask9_9) 9)) (Nat.shiftLeft (Nat.land v mask9_10) 10)) (Nat.shiftLeft (Nat.land v mask9_11) 11)) (Nat.shiftLeft (Nat.land v mask9_12) 12)) (Nat.shiftLeft (Nat.land v mask9_13) 13)
theorem multiply9Eq (v : Nat) : multiply9 v =
    product 112 6132 70 bank9 v 3 11 := rfl

def bank10 := (rates 336 2044 5 7 10 10 <<< 0) +
    (rates 336 2044 5 7 8 10 <<< 112) +
    (rates 336 2044 5 7 28 10 <<< 224)
def mask10_4 := plane 112 6132 70 bank10 4
def mask10_5 := plane 112 6132 70 bank10 5
def mask10_6 := plane 112 6132 70 bank10 6
def mask10_7 := plane 112 6132 70 bank10 7
def mask10_8 := plane 112 6132 70 bank10 8
def mask10_9 := plane 112 6132 70 bank10 9
def mask10_10 := plane 112 6132 70 bank10 10
def mask10_11 := plane 112 6132 70 bank10 11
def mask10_12 := plane 112 6132 70 bank10 12
def mask10_13 := plane 112 6132 70 bank10 13
def mask10_14 := plane 112 6132 70 bank10 14
def multiply10 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask10_4) 4)) (Nat.shiftLeft (Nat.land v mask10_5) 5)) (Nat.shiftLeft (Nat.land v mask10_6) 6)) (Nat.shiftLeft (Nat.land v mask10_7) 7)) (Nat.shiftLeft (Nat.land v mask10_8) 8)) (Nat.shiftLeft (Nat.land v mask10_9) 9)) (Nat.shiftLeft (Nat.land v mask10_10) 10)) (Nat.shiftLeft (Nat.land v mask10_11) 11)) (Nat.shiftLeft (Nat.land v mask10_12) 12)) (Nat.shiftLeft (Nat.land v mask10_13) 13)) (Nat.shiftLeft (Nat.land v mask10_14) 14)
theorem multiply10Eq (v : Nat) : multiply10 v =
    product 112 6132 70 bank10 v 4 11 := rfl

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
  | 0 => Nat.land v (ones 336 2044 * 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735)
  | 1 => Nat.land v (ones 336 2044 * 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735)
  | 2 => Nat.land v (ones 336 2044 * 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735)
  | _ => v

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  let a := base j (b / radius b / 2) 8
  let den := a.2 * 2048 * 8
  let f := ((a.1 <<< 29)+a.2-1)/a.2
  let g := ((1000*a.1 <<< 29)+den-1)/den
  let z := Nat.add (Nat.mul f v) (Nat.mul g (weighted v j))
  let o := prefixOnes ((2044-b)*3)
  allow (Nat.land (Nat.shiftRight (Nat.add z (o * (2^29-1))) 29)
    (o * (2^80-1))) j


namespace Left
def runSide := segment cost fits unit 336 4
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1685, 1503, 1362, 1243, 1138, 1043, 956, 875, 799, 727, 658, 592, 529, 468, 410, 353, 298, 245, 193, 143, 94, 46, 0] 2043 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1685 2043 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1503 1685 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1362 1503 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1243 1362 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1138 1243 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1043 1138 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 956 1043 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 875 956 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 799 875 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 727 799 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 658 727 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 592 658 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 529 592 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 468 529 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 410 468 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 353 410 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 298 353 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 245 298 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 193 245 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 143 193 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 94 143 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 46 94 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 0 46 z22 = z23 := by decide +kernel
def result := z23
theorem chain : Chain runSide 2043 emptyFrame result := by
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
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 336 4 result
#print axioms chain
#print axioms ok
end Left


namespace Right
def runSide := segment cost fits unit 336 5
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1710, 1539, 1406, 1294, 1195, 1106, 1024, 947, 875, 807, 742, 680, 621, 564, 509, 456, 404, 354, 305, 258, 212, 167, 123, 80, 38, 0] 2043 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1710 2043 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1539 1710 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1406 1539 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1294 1406 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1195 1294 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1106 1195 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 1024 1106 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 947 1024 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 875 947 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 807 875 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 742 807 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 680 742 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 621 680 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 564 621 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 509 564 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 456 509 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 404 456 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 354 404 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 305 354 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 258 305 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 212 258 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 167 212 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 123 167 z22 = z23 := by decide +kernel
def z24 := samples.getD 23 emptyFrame
theorem check23 : runSide 80 123 z23 = z24 := by decide +kernel
def z25 := samples.getD 24 emptyFrame
theorem check24 : runSide 38 80 z24 = z25 := by decide +kernel
def z26 := samples.getD 25 emptyFrame
theorem check25 : runSide 0 38 z25 = z26 := by decide +kernel
def result := z26
theorem chain : Chain runSide 2043 emptyFrame result := by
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
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 336 5 result
#print axioms chain
#print axioms ok
end Right

def totals : List Nat := [
  pairedTotal 112 3 2044 0 Left.values.1 Right.values.1,
  pairedTotal 112 3 2044 0 Left.values.2 Right.values.2,
  pairedTotal 112 3 2044 1 Left.values.1 Right.values.1,
  pairedTotal 112 3 2044 1 Left.values.2 Right.values.2,
  pairedTotal 112 3 2044 2 Left.values.1 Right.values.1,
  pairedTotal 112 3 2044 2 Left.values.2 Right.values.2]
def output : List Nat := [1169409781904759553573882326165, 405150715481061058077426280971, 426880290763051915036632841427, 145489594781202131824353681778, 657506955504702810564509952769396, 244031539460130601075633829765915]
theorem calculated : totals = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.D1Plain5P8
