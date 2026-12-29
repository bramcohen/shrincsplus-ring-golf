import Mathlib.Tactic.Eval
import Uniform2754IncompleteSideSweep

namespace Uniform2754.SideEval.Wide.D1Plain2P9
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def unit := 2^78 * ones 120 2
def full := ones 120 4094
def prefixOnes (count : Nat) := Nat.shiftRight full ((4094-count)*120)
def fits (r z : Nat) := Nat.beq (Nat.land z (prefixOnes ((2047-r)*2) * (2^80-1))) z

def bank0 := (rates 240 2047 2 9 7 0 <<< 0)
def mask0_0 := plane 120 4094 80 bank0 0
def mask0_1 := plane 120 4094 80 bank0 1
def mask0_2 := plane 120 4094 80 bank0 2
def multiply0 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask0_0) 0)) (Nat.shiftLeft (Nat.land v mask0_1) 1)) (Nat.shiftLeft (Nat.land v mask0_2) 2)
theorem multiply0Eq (v : Nat) : multiply0 v =
    product 120 4094 80 bank0 v 0 3 := rfl

def bank1 := (rates 240 2047 2 9 7 1 <<< 0)
def mask1_0 := plane 120 4094 80 bank1 0
def mask1_1 := plane 120 4094 80 bank1 1
def mask1_2 := plane 120 4094 80 bank1 2
def mask1_3 := plane 120 4094 80 bank1 3
def multiply1 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask1_0) 0)) (Nat.shiftLeft (Nat.land v mask1_1) 1)) (Nat.shiftLeft (Nat.land v mask1_2) 2)) (Nat.shiftLeft (Nat.land v mask1_3) 3)
theorem multiply1Eq (v : Nat) : multiply1 v =
    product 120 4094 80 bank1 v 0 4 := rfl

def bank2 := (rates 240 2047 2 9 7 2 <<< 0)
def mask2_0 := plane 120 4094 80 bank2 0
def mask2_1 := plane 120 4094 80 bank2 1
def mask2_2 := plane 120 4094 80 bank2 2
def mask2_3 := plane 120 4094 80 bank2 3
def mask2_4 := plane 120 4094 80 bank2 4
def multiply2 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask2_0) 0)) (Nat.shiftLeft (Nat.land v mask2_1) 1)) (Nat.shiftLeft (Nat.land v mask2_2) 2)) (Nat.shiftLeft (Nat.land v mask2_3) 3)) (Nat.shiftLeft (Nat.land v mask2_4) 4)
theorem multiply2Eq (v : Nat) : multiply2 v =
    product 120 4094 80 bank2 v 0 5 := rfl

def bank3 := (rates 240 2047 2 9 7 3 <<< 0)
def mask3_0 := plane 120 4094 80 bank3 0
def mask3_1 := plane 120 4094 80 bank3 1
def mask3_2 := plane 120 4094 80 bank3 2
def mask3_3 := plane 120 4094 80 bank3 3
def mask3_4 := plane 120 4094 80 bank3 4
def mask3_5 := plane 120 4094 80 bank3 5
def multiply3 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask3_0) 0)) (Nat.shiftLeft (Nat.land v mask3_1) 1)) (Nat.shiftLeft (Nat.land v mask3_2) 2)) (Nat.shiftLeft (Nat.land v mask3_3) 3)) (Nat.shiftLeft (Nat.land v mask3_4) 4)) (Nat.shiftLeft (Nat.land v mask3_5) 5)
theorem multiply3Eq (v : Nat) : multiply3 v =
    product 120 4094 80 bank3 v 0 6 := rfl

def bank4 := (rates 240 2047 2 9 7 4 <<< 0)
def mask4_0 := plane 120 4094 80 bank4 0
def mask4_1 := plane 120 4094 80 bank4 1
def mask4_2 := plane 120 4094 80 bank4 2
def mask4_3 := plane 120 4094 80 bank4 3
def mask4_4 := plane 120 4094 80 bank4 4
def mask4_5 := plane 120 4094 80 bank4 5
def mask4_6 := plane 120 4094 80 bank4 6
def multiply4 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask4_0) 0)) (Nat.shiftLeft (Nat.land v mask4_1) 1)) (Nat.shiftLeft (Nat.land v mask4_2) 2)) (Nat.shiftLeft (Nat.land v mask4_3) 3)) (Nat.shiftLeft (Nat.land v mask4_4) 4)) (Nat.shiftLeft (Nat.land v mask4_5) 5)) (Nat.shiftLeft (Nat.land v mask4_6) 6)
theorem multiply4Eq (v : Nat) : multiply4 v =
    product 120 4094 80 bank4 v 0 7 := rfl

def bank5 := (rates 240 2047 2 9 7 5 <<< 0)
def mask5_0 := plane 120 4094 80 bank5 0
def mask5_1 := plane 120 4094 80 bank5 1
def mask5_2 := plane 120 4094 80 bank5 2
def mask5_3 := plane 120 4094 80 bank5 3
def mask5_4 := plane 120 4094 80 bank5 4
def mask5_5 := plane 120 4094 80 bank5 5
def mask5_6 := plane 120 4094 80 bank5 6
def mask5_7 := plane 120 4094 80 bank5 7
def multiply5 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask5_0) 0)) (Nat.shiftLeft (Nat.land v mask5_1) 1)) (Nat.shiftLeft (Nat.land v mask5_2) 2)) (Nat.shiftLeft (Nat.land v mask5_3) 3)) (Nat.shiftLeft (Nat.land v mask5_4) 4)) (Nat.shiftLeft (Nat.land v mask5_5) 5)) (Nat.shiftLeft (Nat.land v mask5_6) 6)) (Nat.shiftLeft (Nat.land v mask5_7) 7)
theorem multiply5Eq (v : Nat) : multiply5 v =
    product 120 4094 80 bank5 v 0 8 := rfl

def bank6 := (rates 240 2047 2 9 7 6 <<< 0)
def mask6_0 := plane 120 4094 80 bank6 0
def mask6_1 := plane 120 4094 80 bank6 1
def mask6_2 := plane 120 4094 80 bank6 2
def mask6_3 := plane 120 4094 80 bank6 3
def mask6_4 := plane 120 4094 80 bank6 4
def mask6_5 := plane 120 4094 80 bank6 5
def mask6_6 := plane 120 4094 80 bank6 6
def mask6_7 := plane 120 4094 80 bank6 7
def mask6_8 := plane 120 4094 80 bank6 8
def multiply6 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask6_0) 0)) (Nat.shiftLeft (Nat.land v mask6_1) 1)) (Nat.shiftLeft (Nat.land v mask6_2) 2)) (Nat.shiftLeft (Nat.land v mask6_3) 3)) (Nat.shiftLeft (Nat.land v mask6_4) 4)) (Nat.shiftLeft (Nat.land v mask6_5) 5)) (Nat.shiftLeft (Nat.land v mask6_6) 6)) (Nat.shiftLeft (Nat.land v mask6_7) 7)) (Nat.shiftLeft (Nat.land v mask6_8) 8)
theorem multiply6Eq (v : Nat) : multiply6 v =
    product 120 4094 80 bank6 v 0 9 := rfl

def bank7 := (rates 240 2047 2 9 7 7 <<< 0)
def mask7_0 := plane 120 4094 80 bank7 0
def mask7_1 := plane 120 4094 80 bank7 1
def mask7_2 := plane 120 4094 80 bank7 2
def mask7_3 := plane 120 4094 80 bank7 3
def mask7_4 := plane 120 4094 80 bank7 4
def mask7_5 := plane 120 4094 80 bank7 5
def mask7_6 := plane 120 4094 80 bank7 6
def mask7_7 := plane 120 4094 80 bank7 7
def mask7_8 := plane 120 4094 80 bank7 8
def mask7_9 := plane 120 4094 80 bank7 9
def multiply7 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask7_0) 0)) (Nat.shiftLeft (Nat.land v mask7_1) 1)) (Nat.shiftLeft (Nat.land v mask7_2) 2)) (Nat.shiftLeft (Nat.land v mask7_3) 3)) (Nat.shiftLeft (Nat.land v mask7_4) 4)) (Nat.shiftLeft (Nat.land v mask7_5) 5)) (Nat.shiftLeft (Nat.land v mask7_6) 6)) (Nat.shiftLeft (Nat.land v mask7_7) 7)) (Nat.shiftLeft (Nat.land v mask7_8) 8)) (Nat.shiftLeft (Nat.land v mask7_9) 9)
theorem multiply7Eq (v : Nat) : multiply7 v =
    product 120 4094 80 bank7 v 0 10 := rfl

def bank8 := (rates 240 2047 2 9 7 8 <<< 0)
def mask8_0 := plane 120 4094 80 bank8 0
def mask8_1 := plane 120 4094 80 bank8 1
def mask8_2 := plane 120 4094 80 bank8 2
def mask8_3 := plane 120 4094 80 bank8 3
def mask8_4 := plane 120 4094 80 bank8 4
def mask8_5 := plane 120 4094 80 bank8 5
def mask8_6 := plane 120 4094 80 bank8 6
def mask8_7 := plane 120 4094 80 bank8 7
def mask8_8 := plane 120 4094 80 bank8 8
def mask8_9 := plane 120 4094 80 bank8 9
def mask8_10 := plane 120 4094 80 bank8 10
def multiply8 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask8_0) 0)) (Nat.shiftLeft (Nat.land v mask8_1) 1)) (Nat.shiftLeft (Nat.land v mask8_2) 2)) (Nat.shiftLeft (Nat.land v mask8_3) 3)) (Nat.shiftLeft (Nat.land v mask8_4) 4)) (Nat.shiftLeft (Nat.land v mask8_5) 5)) (Nat.shiftLeft (Nat.land v mask8_6) 6)) (Nat.shiftLeft (Nat.land v mask8_7) 7)) (Nat.shiftLeft (Nat.land v mask8_8) 8)) (Nat.shiftLeft (Nat.land v mask8_9) 9)) (Nat.shiftLeft (Nat.land v mask8_10) 10)
theorem multiply8Eq (v : Nat) : multiply8 v =
    product 120 4094 80 bank8 v 0 11 := rfl

def bank9 := (rates 240 2047 2 9 7 9 <<< 0)
def mask9_1 := plane 120 4094 80 bank9 1
def mask9_2 := plane 120 4094 80 bank9 2
def mask9_3 := plane 120 4094 80 bank9 3
def mask9_4 := plane 120 4094 80 bank9 4
def mask9_5 := plane 120 4094 80 bank9 5
def mask9_6 := plane 120 4094 80 bank9 6
def mask9_7 := plane 120 4094 80 bank9 7
def mask9_8 := plane 120 4094 80 bank9 8
def mask9_9 := plane 120 4094 80 bank9 9
def mask9_10 := plane 120 4094 80 bank9 10
def mask9_11 := plane 120 4094 80 bank9 11
def multiply9 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask9_1) 1)) (Nat.shiftLeft (Nat.land v mask9_2) 2)) (Nat.shiftLeft (Nat.land v mask9_3) 3)) (Nat.shiftLeft (Nat.land v mask9_4) 4)) (Nat.shiftLeft (Nat.land v mask9_5) 5)) (Nat.shiftLeft (Nat.land v mask9_6) 6)) (Nat.shiftLeft (Nat.land v mask9_7) 7)) (Nat.shiftLeft (Nat.land v mask9_8) 8)) (Nat.shiftLeft (Nat.land v mask9_9) 9)) (Nat.shiftLeft (Nat.land v mask9_10) 10)) (Nat.shiftLeft (Nat.land v mask9_11) 11)
theorem multiply9Eq (v : Nat) : multiply9 v =
    product 120 4094 80 bank9 v 1 11 := rfl

def bank10 := (rates 240 2047 2 9 7 10 <<< 0)
def mask10_2 := plane 120 4094 80 bank10 2
def mask10_3 := plane 120 4094 80 bank10 3
def mask10_4 := plane 120 4094 80 bank10 4
def mask10_5 := plane 120 4094 80 bank10 5
def mask10_6 := plane 120 4094 80 bank10 6
def mask10_7 := plane 120 4094 80 bank10 7
def mask10_8 := plane 120 4094 80 bank10 8
def mask10_9 := plane 120 4094 80 bank10 9
def mask10_10 := plane 120 4094 80 bank10 10
def mask10_11 := plane 120 4094 80 bank10 11
def mask10_12 := plane 120 4094 80 bank10 12
def multiply10 (v : Nat) :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (Nat.shiftLeft (Nat.land v mask10_2) 2)) (Nat.shiftLeft (Nat.land v mask10_3) 3)) (Nat.shiftLeft (Nat.land v mask10_4) 4)) (Nat.shiftLeft (Nat.land v mask10_5) 5)) (Nat.shiftLeft (Nat.land v mask10_6) 6)) (Nat.shiftLeft (Nat.land v mask10_7) 7)) (Nat.shiftLeft (Nat.land v mask10_8) 8)) (Nat.shiftLeft (Nat.land v mask10_9) 9)) (Nat.shiftLeft (Nat.land v mask10_10) 10)) (Nat.shiftLeft (Nat.land v mask10_11) 11)) (Nat.shiftLeft (Nat.land v mask10_12) 12)
theorem multiply10Eq (v : Nat) : multiply10 v =
    product 120 4094 80 bank10 v 2 11 := rfl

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
  | 0 => Nat.land v (ones 240 2047 * 1329227995784915872903807060280344575)
  | 1 => Nat.land v (ones 240 2047 * 1329227995784915872903807060280344575)
  | 2 => Nat.land v (ones 240 2047 * 1329227995784915872903807060280344575)
  | _ => v

def cost (b v : Nat) :=
  let j := 10-(radius b).log2
  let a := base j (b / radius b / 2) 9
  let den := a.2 * 2048 * 9
  let f := ((a.1 <<< 29)+a.2-1)/a.2
  let g := ((1000*a.1 <<< 29)+den-1)/den
  let z := Nat.add (Nat.mul f v) (Nat.mul g (weighted v j))
  let o := prefixOnes ((2047-b)*2)
  allow (Nat.land (Nat.shiftRight (Nat.add z (o * (2^29-1))) 29)
    (o * (2^90-1))) j


namespace Left
def runSide := segment cost fits unit 240 1
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1469, 1194, 982, 803, 645, 502, 371, 249, 134, 26, 0] 2046 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1469 2046 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1194 1469 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 982 1194 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 803 982 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 645 803 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 502 645 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 371 502 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 249 371 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 134 249 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 26 134 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 0 26 z10 = z11 := by decide +kernel
def result := z11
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
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 240 1 result
#print axioms chain
#print axioms ok
end Left


namespace Right
def runSide := segment cost fits unit 240 2
def z0 := emptyFrame
def samples : List Frame := eval% proposals runSide [1526, 1275, 1082, 919, 775, 645, 525, 414, 309, 210, 116, 26, 0] 2046 emptyFrame

def z1 := samples.getD 0 emptyFrame
theorem check0 : runSide 1526 2046 z0 = z1 := by decide +kernel
def z2 := samples.getD 1 emptyFrame
theorem check1 : runSide 1275 1526 z1 = z2 := by decide +kernel
def z3 := samples.getD 2 emptyFrame
theorem check2 : runSide 1082 1275 z2 = z3 := by decide +kernel
def z4 := samples.getD 3 emptyFrame
theorem check3 : runSide 919 1082 z3 = z4 := by decide +kernel
def z5 := samples.getD 4 emptyFrame
theorem check4 : runSide 775 919 z4 = z5 := by decide +kernel
def z6 := samples.getD 5 emptyFrame
theorem check5 : runSide 645 775 z5 = z6 := by decide +kernel
def z7 := samples.getD 6 emptyFrame
theorem check6 : runSide 525 645 z6 = z7 := by decide +kernel
def z8 := samples.getD 7 emptyFrame
theorem check7 : runSide 414 525 z7 = z8 := by decide +kernel
def z9 := samples.getD 8 emptyFrame
theorem check8 : runSide 309 414 z8 = z9 := by decide +kernel
def z10 := samples.getD 9 emptyFrame
theorem check9 : runSide 210 309 z9 = z10 := by decide +kernel
def z11 := samples.getD 10 emptyFrame
theorem check10 : runSide 116 210 z10 = z11 := by decide +kernel
def z12 := samples.getD 11 emptyFrame
theorem check11 : runSide 26 116 z11 = z12 := by decide +kernel
def z13 := samples.getD 12 emptyFrame
theorem check12 : runSide 0 26 z12 = z13 := by decide +kernel
def result := z13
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
  exact .done _
theorem ok : result.2.2 = true := by decide +kernel
def values := roots unit 240 2 result
#print axioms chain
#print axioms ok
end Right

def totals : List Nat := [
  pairedTotal 120 2 2047 0 Left.values.1 Right.values.1,
  pairedTotal 120 2 2047 0 Left.values.2 Right.values.2]
def output : List Nat := [33293756256021201895987651012483037, 9968623460502453937413935778090604]
theorem calculated : totals = output := by decide +kernel
#print axioms calculated
end Uniform2754.SideEval.Wide.D1Plain2P9
