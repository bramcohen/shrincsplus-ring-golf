import Mathlib.Tactic.Eval
import Uniform2754IncompleteSideSamples

namespace Uniform2754.SideEval.Wide.D1Mixed2M0C28P7
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option Elab.async false

def unit := 2^76
def full := ones 128 8188
def prefixOnes (count : Nat) := Nat.shiftRight full ((8188-count)*128)
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes ((2047-r)*4) * (2^78-1))) z

def bank0 := rates 512 2047 2 9 28 0 * ones 128 4
def mask0_0 := plane 128 8188 78 bank0 0
def mask0_1 := plane 128 8188 78 bank0 1
def mask0_2 := plane 128 8188 78 bank0 2
def mask0_3 := plane 128 8188 78 bank0 3
def mask0_4 := plane 128 8188 78 bank0 4
def multiply0 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask0_0) 0)) (Nat.shiftLeft (Nat.land v mask0_1) 1)) (Nat.shiftLeft (Nat.land v mask0_2) 2)) (Nat.shiftLeft (Nat.land v mask0_3) 3)) (Nat.shiftLeft (Nat.land v mask0_4) 4)
theorem multiply0Eq (v : Nat) : multiply0 v =
    product 128 8188 78 bank0 v 0 5 := rfl

def bank1 := rates 512 2047 2 9 28 1 * ones 128 4
def mask1_0 := plane 128 8188 78 bank1 0
def mask1_1 := plane 128 8188 78 bank1 1
def mask1_2 := plane 128 8188 78 bank1 2
def mask1_3 := plane 128 8188 78 bank1 3
def mask1_4 := plane 128 8188 78 bank1 4
def mask1_5 := plane 128 8188 78 bank1 5
def multiply1 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask1_0) 0)) (Nat.shiftLeft (Nat.land v mask1_1) 1)) (Nat.shiftLeft (Nat.land v mask1_2) 2)) (Nat.shiftLeft (Nat.land v mask1_3) 3)) (Nat.shiftLeft (Nat.land v mask1_4) 4)) (Nat.shiftLeft (Nat.land v mask1_5) 5)
theorem multiply1Eq (v : Nat) : multiply1 v =
    product 128 8188 78 bank1 v 0 6 := rfl

def bank2 := rates 512 2047 2 9 28 2 * ones 128 4
def mask2_0 := plane 128 8188 78 bank2 0
def mask2_1 := plane 128 8188 78 bank2 1
def mask2_2 := plane 128 8188 78 bank2 2
def mask2_3 := plane 128 8188 78 bank2 3
def mask2_4 := plane 128 8188 78 bank2 4
def mask2_5 := plane 128 8188 78 bank2 5
def mask2_6 := plane 128 8188 78 bank2 6
def multiply2 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask2_0) 0)) (Nat.shiftLeft (Nat.land v mask2_1) 1)) (Nat.shiftLeft (Nat.land v mask2_2) 2)) (Nat.shiftLeft (Nat.land v mask2_3) 3)) (Nat.shiftLeft (Nat.land v mask2_4) 4)) (Nat.shiftLeft (Nat.land v mask2_5) 5)) (Nat.shiftLeft (Nat.land v mask2_6) 6)
theorem multiply2Eq (v : Nat) : multiply2 v =
    product 128 8188 78 bank2 v 0 7 := rfl

def bank3 := rates 512 2047 2 9 28 3 * ones 128 4
def mask3_0 := plane 128 8188 78 bank3 0
def mask3_1 := plane 128 8188 78 bank3 1
def mask3_2 := plane 128 8188 78 bank3 2
def mask3_3 := plane 128 8188 78 bank3 3
def mask3_4 := plane 128 8188 78 bank3 4
def mask3_5 := plane 128 8188 78 bank3 5
def mask3_6 := plane 128 8188 78 bank3 6
def mask3_7 := plane 128 8188 78 bank3 7
def multiply3 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask3_0) 0)) (Nat.shiftLeft (Nat.land v mask3_1) 1)) (Nat.shiftLeft (Nat.land v mask3_2) 2)) (Nat.shiftLeft (Nat.land v mask3_3) 3)) (Nat.shiftLeft (Nat.land v mask3_4) 4)) (Nat.shiftLeft (Nat.land v mask3_5) 5)) (Nat.shiftLeft (Nat.land v mask3_6) 6)) (Nat.shiftLeft (Nat.land v mask3_7) 7)
theorem multiply3Eq (v : Nat) : multiply3 v =
    product 128 8188 78 bank3 v 0 8 := rfl

def bank4 := rates 512 2047 2 9 28 4 * ones 128 4
def mask4_0 := plane 128 8188 78 bank4 0
def mask4_1 := plane 128 8188 78 bank4 1
def mask4_2 := plane 128 8188 78 bank4 2
def mask4_3 := plane 128 8188 78 bank4 3
def mask4_4 := plane 128 8188 78 bank4 4
def mask4_5 := plane 128 8188 78 bank4 5
def mask4_6 := plane 128 8188 78 bank4 6
def mask4_7 := plane 128 8188 78 bank4 7
def mask4_8 := plane 128 8188 78 bank4 8
def multiply4 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask4_0) 0)) (Nat.shiftLeft (Nat.land v mask4_1) 1)) (Nat.shiftLeft (Nat.land v mask4_2) 2)) (Nat.shiftLeft (Nat.land v mask4_3) 3)) (Nat.shiftLeft (Nat.land v mask4_4) 4)) (Nat.shiftLeft (Nat.land v mask4_5) 5)) (Nat.shiftLeft (Nat.land v mask4_6) 6)) (Nat.shiftLeft (Nat.land v mask4_7) 7)) (Nat.shiftLeft (Nat.land v mask4_8) 8)
theorem multiply4Eq (v : Nat) : multiply4 v =
    product 128 8188 78 bank4 v 0 9 := rfl

def bank5 := rates 512 2047 2 9 28 5 * ones 128 4
def mask5_0 := plane 128 8188 78 bank5 0
def mask5_1 := plane 128 8188 78 bank5 1
def mask5_2 := plane 128 8188 78 bank5 2
def mask5_3 := plane 128 8188 78 bank5 3
def mask5_4 := plane 128 8188 78 bank5 4
def mask5_5 := plane 128 8188 78 bank5 5
def mask5_6 := plane 128 8188 78 bank5 6
def mask5_7 := plane 128 8188 78 bank5 7
def mask5_8 := plane 128 8188 78 bank5 8
def mask5_9 := plane 128 8188 78 bank5 9
def multiply5 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask5_0) 0)) (Nat.shiftLeft (Nat.land v mask5_1) 1)) (Nat.shiftLeft (Nat.land v mask5_2) 2)) (Nat.shiftLeft (Nat.land v mask5_3) 3)) (Nat.shiftLeft (Nat.land v mask5_4) 4)) (Nat.shiftLeft (Nat.land v mask5_5) 5)) (Nat.shiftLeft (Nat.land v mask5_6) 6)) (Nat.shiftLeft (Nat.land v mask5_7) 7)) (Nat.shiftLeft (Nat.land v mask5_8) 8)) (Nat.shiftLeft (Nat.land v mask5_9) 9)
theorem multiply5Eq (v : Nat) : multiply5 v =
    product 128 8188 78 bank5 v 0 10 := rfl

def bank6 := rates 512 2047 2 9 28 6 * ones 128 4
def mask6_0 := plane 128 8188 78 bank6 0
def mask6_1 := plane 128 8188 78 bank6 1
def mask6_2 := plane 128 8188 78 bank6 2
def mask6_3 := plane 128 8188 78 bank6 3
def mask6_4 := plane 128 8188 78 bank6 4
def mask6_5 := plane 128 8188 78 bank6 5
def mask6_6 := plane 128 8188 78 bank6 6
def mask6_7 := plane 128 8188 78 bank6 7
def mask6_8 := plane 128 8188 78 bank6 8
def mask6_9 := plane 128 8188 78 bank6 9
def mask6_10 := plane 128 8188 78 bank6 10
def multiply6 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask6_0) 0)) (Nat.shiftLeft (Nat.land v mask6_1) 1)) (Nat.shiftLeft (Nat.land v mask6_2) 2)) (Nat.shiftLeft (Nat.land v mask6_3) 3)) (Nat.shiftLeft (Nat.land v mask6_4) 4)) (Nat.shiftLeft (Nat.land v mask6_5) 5)) (Nat.shiftLeft (Nat.land v mask6_6) 6)) (Nat.shiftLeft (Nat.land v mask6_7) 7)) (Nat.shiftLeft (Nat.land v mask6_8) 8)) (Nat.shiftLeft (Nat.land v mask6_9) 9)) (Nat.shiftLeft (Nat.land v mask6_10) 10)
theorem multiply6Eq (v : Nat) : multiply6 v =
    product 128 8188 78 bank6 v 0 11 := rfl

def bank7 := rates 512 2047 2 9 28 7 * ones 128 4
def mask7_0 := plane 128 8188 78 bank7 0
def mask7_1 := plane 128 8188 78 bank7 1
def mask7_2 := plane 128 8188 78 bank7 2
def mask7_3 := plane 128 8188 78 bank7 3
def mask7_4 := plane 128 8188 78 bank7 4
def mask7_5 := plane 128 8188 78 bank7 5
def mask7_6 := plane 128 8188 78 bank7 6
def mask7_7 := plane 128 8188 78 bank7 7
def mask7_8 := plane 128 8188 78 bank7 8
def mask7_9 := plane 128 8188 78 bank7 9
def mask7_10 := plane 128 8188 78 bank7 10
def mask7_11 := plane 128 8188 78 bank7 11
def multiply7 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask7_0) 0)) (Nat.shiftLeft (Nat.land v mask7_1) 1)) (Nat.shiftLeft (Nat.land v mask7_2) 2)) (Nat.shiftLeft (Nat.land v mask7_3) 3)) (Nat.shiftLeft (Nat.land v mask7_4) 4)) (Nat.shiftLeft (Nat.land v mask7_5) 5)) (Nat.shiftLeft (Nat.land v mask7_6) 6)) (Nat.shiftLeft (Nat.land v mask7_7) 7)) (Nat.shiftLeft (Nat.land v mask7_8) 8)) (Nat.shiftLeft (Nat.land v mask7_9) 9)) (Nat.shiftLeft (Nat.land v mask7_10) 10)) (Nat.shiftLeft (Nat.land v mask7_11) 11)
theorem multiply7Eq (v : Nat) : multiply7 v =
    product 128 8188 78 bank7 v 0 12 := rfl

def bank8 := rates 512 2047 2 9 28 8 * ones 128 4
def mask8_0 := plane 128 8188 78 bank8 0
def mask8_1 := plane 128 8188 78 bank8 1
def mask8_2 := plane 128 8188 78 bank8 2
def mask8_3 := plane 128 8188 78 bank8 3
def mask8_4 := plane 128 8188 78 bank8 4
def mask8_5 := plane 128 8188 78 bank8 5
def mask8_6 := plane 128 8188 78 bank8 6
def mask8_7 := plane 128 8188 78 bank8 7
def mask8_8 := plane 128 8188 78 bank8 8
def mask8_9 := plane 128 8188 78 bank8 9
def mask8_10 := plane 128 8188 78 bank8 10
def mask8_11 := plane 128 8188 78 bank8 11
def mask8_12 := plane 128 8188 78 bank8 12
def multiply8 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask8_0) 0)) (Nat.shiftLeft (Nat.land v mask8_1) 1)) (Nat.shiftLeft (Nat.land v mask8_2) 2)) (Nat.shiftLeft (Nat.land v mask8_3) 3)) (Nat.shiftLeft (Nat.land v mask8_4) 4)) (Nat.shiftLeft (Nat.land v mask8_5) 5)) (Nat.shiftLeft (Nat.land v mask8_6) 6)) (Nat.shiftLeft (Nat.land v mask8_7) 7)) (Nat.shiftLeft (Nat.land v mask8_8) 8)) (Nat.shiftLeft (Nat.land v mask8_9) 9)) (Nat.shiftLeft (Nat.land v mask8_10) 10)) (Nat.shiftLeft (Nat.land v mask8_11) 11)) (Nat.shiftLeft (Nat.land v mask8_12) 12)
theorem multiply8Eq (v : Nat) : multiply8 v =
    product 128 8188 78 bank8 v 0 13 := rfl

def bank9 := rates 512 2047 2 9 28 9 * ones 128 4
def mask9_1 := plane 128 8188 78 bank9 1
def mask9_2 := plane 128 8188 78 bank9 2
def mask9_3 := plane 128 8188 78 bank9 3
def mask9_4 := plane 128 8188 78 bank9 4
def mask9_5 := plane 128 8188 78 bank9 5
def mask9_6 := plane 128 8188 78 bank9 6
def mask9_7 := plane 128 8188 78 bank9 7
def mask9_8 := plane 128 8188 78 bank9 8
def mask9_9 := plane 128 8188 78 bank9 9
def mask9_10 := plane 128 8188 78 bank9 10
def mask9_11 := plane 128 8188 78 bank9 11
def mask9_12 := plane 128 8188 78 bank9 12
def mask9_13 := plane 128 8188 78 bank9 13
def multiply9 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask9_1) 1)) (Nat.shiftLeft (Nat.land v mask9_2) 2)) (Nat.shiftLeft (Nat.land v mask9_3) 3)) (Nat.shiftLeft (Nat.land v mask9_4) 4)) (Nat.shiftLeft (Nat.land v mask9_5) 5)) (Nat.shiftLeft (Nat.land v mask9_6) 6)) (Nat.shiftLeft (Nat.land v mask9_7) 7)) (Nat.shiftLeft (Nat.land v mask9_8) 8)) (Nat.shiftLeft (Nat.land v mask9_9) 9)) (Nat.shiftLeft (Nat.land v mask9_10) 10)) (Nat.shiftLeft (Nat.land v mask9_11) 11)) (Nat.shiftLeft (Nat.land v mask9_12) 12)) (Nat.shiftLeft (Nat.land v mask9_13) 13)
theorem multiply9Eq (v : Nat) : multiply9 v =
    product 128 8188 78 bank9 v 1 13 := rfl

def bank10 := rates 512 2047 2 9 28 10 * ones 128 4
def mask10_2 := plane 128 8188 78 bank10 2
def mask10_3 := plane 128 8188 78 bank10 3
def mask10_4 := plane 128 8188 78 bank10 4
def mask10_5 := plane 128 8188 78 bank10 5
def mask10_6 := plane 128 8188 78 bank10 6
def mask10_7 := plane 128 8188 78 bank10 7
def mask10_8 := plane 128 8188 78 bank10 8
def mask10_9 := plane 128 8188 78 bank10 9
def mask10_10 := plane 128 8188 78 bank10 10
def mask10_11 := plane 128 8188 78 bank10 11
def mask10_12 := plane 128 8188 78 bank10 12
def mask10_13 := plane 128 8188 78 bank10 13
def mask10_14 := plane 128 8188 78 bank10 14
def multiply10 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask10_2) 2)) (Nat.shiftLeft (Nat.land v mask10_3) 3)) (Nat.shiftLeft (Nat.land v mask10_4) 4)) (Nat.shiftLeft (Nat.land v mask10_5) 5)) (Nat.shiftLeft (Nat.land v mask10_6) 6)) (Nat.shiftLeft (Nat.land v mask10_7) 7)) (Nat.shiftLeft (Nat.land v mask10_8) 8)) (Nat.shiftLeft (Nat.land v mask10_9) 9)) (Nat.shiftLeft (Nat.land v mask10_10) 10)) (Nat.shiftLeft (Nat.land v mask10_11) 11)) (Nat.shiftLeft (Nat.land v mask10_12) 12)) (Nat.shiftLeft (Nat.land v mask10_13) 13)) (Nat.shiftLeft (Nat.land v mask10_14) 14)
theorem multiply10Eq (v : Nat) : multiply10 v =
    product 128 8188 78 bank10 v 2 13 := rfl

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

def move1 := ones 512 2047 * ((2^128-1)*(1+2^256))
def move2 := ones 512 2047 * (2^256-1)
def marked (b z : Nat) :=
  let x := b / 2
  let d := min x (1024-x)
  let den := 7 * max 24 (2^(1+Nat.log2 (2*d+1)))
  let a := ((1000 <<< 17)+den-1)/den
  if d < 512 then
    if x < 512 then Nat.mul a (Nat.shiftLeft (Nat.land z move1) 128)
    else Nat.mul a (Nat.shiftLeft (Nat.land z move2) 256)
  else 0

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  if j < 0 then 0 else
    let z := Nat.add (Nat.mul 58721 v) (Nat.shiftLeft (weighted v j) 12)
    let o := prefixOnes ((2047-b)*4)
    let u := if j = 10 then Nat.add (Nat.shiftLeft z 17) (marked b z) else Nat.shiftLeft z 17
    Nat.land (Nat.shiftRight (Nat.add u (o * (2^40-1))) 40) (o * (2^88-1))

def source (b v : Nat) :=
  let den := 1000*b
  let f := ((7 * max b 24 <<< 23)+den-1)/den
  Nat.shiftLeft (roundUp 128 ((2047-b)*4) 88 23 (Nat.mul f v)) (512*b)


namespace Left
def runSide := segment cost fits unit 512 1
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1685, 1502, 1361, 1241, 1136, 1041, 1024, 953, 871, 794, 721, 652, 586, 523, 512, 462, 403, 346, 291, 256, 238, 186, 135, 128, 86, 64, 38, 32, 16, 8, 4, 2, 0] 2046 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1685 2046 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1502 1685 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1361 1502 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1241 1361 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1136 1241 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1041 1136 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 1024 1041 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 953 1024 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 871 953 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 794 871 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 721 794 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 652 721 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 586 652 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 523 586 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 512 523 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 462 512 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 403 462 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 346 403 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 291 346 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 256 291 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 238 256 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 186 238 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 135 186 z22 = z23 := by decide +kernel
def z24 := samples.getD 23 emptyFrame
theorem check23 : runSide 128 135 z23 = z24 := by decide +kernel
def z25 := samples.getD 24 emptyFrame
theorem check24 : runSide 86 128 z24 = z25 := by decide +kernel
def z26 := samples.getD 25 emptyFrame
theorem check25 : runSide 64 86 z25 = z26 := by decide +kernel
def z27 := samples.getD 26 emptyFrame
theorem check26 : runSide 38 64 z26 = z27 := by decide +kernel
def z28 := samples.getD 27 emptyFrame
theorem check27 : runSide 32 38 z27 = z28 := by decide +kernel
def z29 := samples.getD 28 emptyFrame
theorem check28 : runSide 16 32 z28 = z29 := by decide +kernel
def z30 := samples.getD 29 emptyFrame
theorem check29 : runSide 8 16 z29 = z30 := by decide +kernel
def z31 := samples.getD 30 emptyFrame
theorem check30 : runSide 4 8 z30 = z31 := by decide +kernel
def z32 := samples.getD 31 emptyFrame
theorem check31 : runSide 2 4 z31 = z32 := by decide +kernel
def z33 := samples.getD 32 emptyFrame
theorem check32 : runSide 0 2 z32 = z33 := by decide +kernel
def result := z33
theorem chain : Chain runSide 2046 emptyFrame result := by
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
  refine .step (by decide) check27 ?_
  refine .step (by decide) check28 ?_
  refine .step (by decide) check29 ?_
  refine .step (by decide) check30 ?_
  refine .step (by decide) check31 ?_
  refine .step (by decide) check32 ?_
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def plain := unit + tally 0 result.1
def boundary := source 2 (unit + tally 2 z32.1) +
    source 4 (unit + tally 2 z31.1) +
    source 8 (unit + tally 2 z30.1) +
    source 16 (unit + tally 2 z29.1) +
    source 32 (unit + tally 2 z28.1) +
    source 64 (unit + tally 2 z26.1) +
    source 128 (unit + tally 2 z24.1) +
    source 256 (unit + tally 2 z20.1) +
    source 512 (unit + tally 2 z15.1) +
    source 1024 (unit + tally 2 z7.1)
theorem plainFits : plain < 2^1048064 := by decide +kernel
theorem boundaryFits : boundary < 2^1048064 := by decide +kernel
#print axioms plainFits
#print axioms boundaryFits
#print axioms chain
#print axioms ok
end Left


namespace Right
def runSide := segment cost fits unit 512 2
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1723, 1557, 1428, 1319, 1223, 1136, 1056, 1024, 981, 911, 845, 782, 722, 664, 608, 554, 512, 502, 452, 403, 356, 310, 265, 256, 221, 178, 136, 128, 95, 64, 55, 32, 16, 15, 8, 4, 2, 0] 2046 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1723 2046 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1557 1723 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1428 1557 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 1319 1428 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 1223 1319 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 1136 1223 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 1056 1136 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 1024 1056 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 981 1024 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 911 981 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 845 911 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 782 845 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 722 782 z12 = z13 := by decide +kernel
def z14 := samples.getD 13 emptyFrame
theorem check13 : runSide 664 722 z13 = z14 := by decide +kernel
def z15 := samples.getD 14 emptyFrame
theorem check14 : runSide 608 664 z14 = z15 := by decide +kernel
def z16 := samples.getD 15 emptyFrame
theorem check15 : runSide 554 608 z15 = z16 := by decide +kernel
def z17 := samples.getD 16 emptyFrame
theorem check16 : runSide 512 554 z16 = z17 := by decide +kernel
def z18 := samples.getD 17 emptyFrame
theorem check17 : runSide 502 512 z17 = z18 := by decide +kernel
def z19 := samples.getD 18 emptyFrame
theorem check18 : runSide 452 502 z18 = z19 := by decide +kernel
def z20 := samples.getD 19 emptyFrame
theorem check19 : runSide 403 452 z19 = z20 := by decide +kernel
def z21 := samples.getD 20 emptyFrame
theorem check20 : runSide 356 403 z20 = z21 := by decide +kernel
def z22 := samples.getD 21 emptyFrame
theorem check21 : runSide 310 356 z21 = z22 := by decide +kernel
def z23 := samples.getD 22 emptyFrame
theorem check22 : runSide 265 310 z22 = z23 := by decide +kernel
def z24 := samples.getD 23 emptyFrame
theorem check23 : runSide 256 265 z23 = z24 := by decide +kernel
def z25 := samples.getD 24 emptyFrame
theorem check24 : runSide 221 256 z24 = z25 := by decide +kernel
def z26 := samples.getD 25 emptyFrame
theorem check25 : runSide 178 221 z25 = z26 := by decide +kernel
def z27 := samples.getD 26 emptyFrame
theorem check26 : runSide 136 178 z26 = z27 := by decide +kernel
def z28 := samples.getD 27 emptyFrame
theorem check27 : runSide 128 136 z27 = z28 := by decide +kernel
def z29 := samples.getD 28 emptyFrame
theorem check28 : runSide 95 128 z28 = z29 := by decide +kernel
def z30 := samples.getD 29 emptyFrame
theorem check29 : runSide 64 95 z29 = z30 := by decide +kernel
def z31 := samples.getD 30 emptyFrame
theorem check30 : runSide 55 64 z30 = z31 := by decide +kernel
def z32 := samples.getD 31 emptyFrame
theorem check31 : runSide 32 55 z31 = z32 := by decide +kernel
def z33 := samples.getD 32 emptyFrame
theorem check32 : runSide 16 32 z32 = z33 := by decide +kernel
def z34 := samples.getD 33 emptyFrame
theorem check33 : runSide 15 16 z33 = z34 := by decide +kernel
def z35 := samples.getD 34 emptyFrame
theorem check34 : runSide 8 15 z34 = z35 := by decide +kernel
def z36 := samples.getD 35 emptyFrame
theorem check35 : runSide 4 8 z35 = z36 := by decide +kernel
def z37 := samples.getD 36 emptyFrame
theorem check36 : runSide 2 4 z36 = z37 := by decide +kernel
def z38 := samples.getD 37 emptyFrame
theorem check37 : runSide 0 2 z37 = z38 := by decide +kernel
def result := z38
theorem chain : Chain runSide 2046 emptyFrame result := by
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
  refine .step (by decide) check27 ?_
  refine .step (by decide) check28 ?_
  refine .step (by decide) check29 ?_
  refine .step (by decide) check30 ?_
  refine .step (by decide) check31 ?_
  refine .step (by decide) check32 ?_
  refine .step (by decide) check33 ?_
  refine .step (by decide) check34 ?_
  refine .step (by decide) check35 ?_
  refine .step (by decide) check36 ?_
  refine .step (by decide) check37 ?_
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def plain := unit + tally 0 result.1
def boundary := source 2 (unit + tally 3 z37.1) +
    source 4 (unit + tally 3 z36.1) +
    source 8 (unit + tally 3 z35.1) +
    source 16 (unit + tally 3 z33.1) +
    source 32 (unit + tally 3 z32.1) +
    source 64 (unit + tally 3 z30.1) +
    source 128 (unit + tally 3 z28.1) +
    source 256 (unit + tally 3 z24.1) +
    source 512 (unit + tally 3 z17.1) +
    source 1024 (unit + tally 3 z8.1)
theorem plainFits : plain < 2^1048064 := by decide +kernel
theorem boundaryFits : boundary < 2^1048064 := by decide +kernel
#print axioms plainFits
#print axioms boundaryFits
#print axioms chain
#print axioms ok
end Right

def Left0 := isolate 128 4 2047 0 Left.plain
def Left1 := isolate 128 4 2047 1 Left.plain
def Left2 := isolate 128 4 2047 2 Left.plain
def Left3 := isolate 128 4 2047 3 Left.plain
def Left4 := isolate 128 4 2047 0 Left.boundary
def Left5 := isolate 128 4 2047 1 Left.boundary
def Left6 := isolate 128 4 2047 2 Left.boundary
def Left7 := isolate 128 4 2047 3 Left.boundary
def Right0 := isolate 128 4 2047 0 Right.plain
def Right1 := isolate 128 4 2047 1 Right.plain
def Right2 := isolate 128 4 2047 2 Right.plain
def Right3 := isolate 128 4 2047 3 Right.plain
def Right4 := isolate 128 4 2047 0 Right.boundary
def Right5 := isolate 128 4 2047 1 Right.boundary
def Right6 := isolate 128 4 2047 2 Right.boundary
def Right7 := isolate 128 4 2047 3 Right.boundary
def total := (((Left0 * Right0) >>> 1047552) &&& (2^512-1)) +
    (((Left0 * Right6) >>> 1047552) &&& (2^512-1)) +
    (((Left1 * Right4) >>> 1047552) &&& (2^512-1)) +
    (((Left4 * Right1) >>> 1047552) &&& (2^512-1)) +
    (((Left4 * Right7) >>> 1047552) &&& (2^512-1)) +
    (((Left5 * Right5) >>> 1047552) &&& (2^512-1)) +
    (((Left6 * Right0) >>> 1047552) &&& (2^512-1)) +
    (((Left6 * Right6) >>> 1047552) &&& (2^512-1)) +
    (((Left7 * Right4) >>> 1047552) &&& (2^512-1))
def output : Nat := 937453203337682027860721375378964695
theorem calculated : total = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.D1Mixed2M0C28P7
