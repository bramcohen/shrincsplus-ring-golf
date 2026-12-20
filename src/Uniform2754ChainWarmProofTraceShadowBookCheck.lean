-- Regenerate with python3 generators/Uniform2754ShadowBookCheck.py
-- Inputs are the two width-16 books and stored cubes imported by ShadowBookData.
import Uniform2754ChainWarmProofTraceShadowBookData

namespace WarmCore.Intake.Shadow
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

private theorem block_true_0_0 : check16Block true 0 0 = true := by decide +kernel
private theorem row_true_0 : check16 true 0 = true := by
  change [0].all (check16Block true 0) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_0_0]

private theorem block_true_1_0 : check16Block true 1 0 = true := by decide +kernel
private theorem block_true_1_1 : check16Block true 1 1 = true := by decide +kernel
private theorem row_true_1 : check16 true 1 = true := by
  change [0, 1].all (check16Block true 1) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_1_0, block_true_1_1]

private theorem block_true_2_0 : check16Block true 2 0 = true := by decide +kernel
private theorem block_true_2_1 : check16Block true 2 1 = true := by decide +kernel
private theorem block_true_2_2 : check16Block true 2 2 = true := by decide +kernel
private theorem row_true_2 : check16 true 2 = true := by
  change [0, 1, 2].all (check16Block true 2) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_2_0, block_true_2_1, block_true_2_2]

private theorem block_true_3_0 : check16Block true 3 0 = true := by decide +kernel
private theorem block_true_3_1 : check16Block true 3 1 = true := by decide +kernel
private theorem block_true_3_2 : check16Block true 3 2 = true := by decide +kernel
private theorem block_true_3_3 : check16Block true 3 3 = true := by decide +kernel
private theorem row_true_3 : check16 true 3 = true := by
  change [0, 1, 2, 3].all (check16Block true 3) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_3_0, block_true_3_1, block_true_3_2, block_true_3_3]

private theorem block_true_4_0 : check16Block true 4 0 = true := by decide +kernel
private theorem block_true_4_1 : check16Block true 4 1 = true := by decide +kernel
private theorem block_true_4_2 : check16Block true 4 2 = true := by decide +kernel
private theorem block_true_4_3 : check16Block true 4 3 = true := by decide +kernel
private theorem block_true_4_4 : check16Block true 4 4 = true := by decide +kernel
private theorem row_true_4 : check16 true 4 = true := by
  change [0, 1, 2, 3, 4].all (check16Block true 4) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_4_0, block_true_4_1, block_true_4_2, block_true_4_3,
    block_true_4_4]

private theorem block_true_5_0 : check16Block true 5 0 = true := by decide +kernel
private theorem block_true_5_1 : check16Block true 5 1 = true := by decide +kernel
private theorem block_true_5_2 : check16Block true 5 2 = true := by decide +kernel
private theorem block_true_5_3 : check16Block true 5 3 = true := by decide +kernel
private theorem block_true_5_4 : check16Block true 5 4 = true := by decide +kernel
private theorem block_true_5_5 : check16Block true 5 5 = true := by decide +kernel
private theorem row_true_5 : check16 true 5 = true := by
  change [0, 1, 2, 3, 4, 5].all (check16Block true 5) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_5_0, block_true_5_1, block_true_5_2, block_true_5_3,
    block_true_5_4, block_true_5_5]

private theorem block_true_6_0 : check16Block true 6 0 = true := by decide +kernel
private theorem block_true_6_1 : check16Block true 6 1 = true := by decide +kernel
private theorem block_true_6_2 : check16Block true 6 2 = true := by decide +kernel
private theorem block_true_6_3 : check16Block true 6 3 = true := by decide +kernel
private theorem block_true_6_4 : check16Block true 6 4 = true := by decide +kernel
private theorem block_true_6_5 : check16Block true 6 5 = true := by decide +kernel
private theorem block_true_6_6 : check16Block true 6 6 = true := by decide +kernel
private theorem row_true_6 : check16 true 6 = true := by
  change [0, 1, 2, 3, 4, 5, 6].all (check16Block true 6) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_6_0, block_true_6_1, block_true_6_2, block_true_6_3,
    block_true_6_4, block_true_6_5, block_true_6_6]

private theorem block_true_7_0 : check16Block true 7 0 = true := by decide +kernel
private theorem block_true_7_1 : check16Block true 7 1 = true := by decide +kernel
private theorem block_true_7_2 : check16Block true 7 2 = true := by decide +kernel
private theorem block_true_7_3 : check16Block true 7 3 = true := by decide +kernel
private theorem block_true_7_4 : check16Block true 7 4 = true := by decide +kernel
private theorem block_true_7_5 : check16Block true 7 5 = true := by decide +kernel
private theorem block_true_7_6 : check16Block true 7 6 = true := by decide +kernel
private theorem block_true_7_7 : check16Block true 7 7 = true := by decide +kernel
private theorem row_true_7 : check16 true 7 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7].all (check16Block true 7) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_7_0, block_true_7_1, block_true_7_2, block_true_7_3,
    block_true_7_4, block_true_7_5, block_true_7_6, block_true_7_7]

private theorem block_true_8_0 : check16Block true 8 0 = true := by decide +kernel
private theorem block_true_8_1 : check16Block true 8 1 = true := by decide +kernel
private theorem block_true_8_2 : check16Block true 8 2 = true := by decide +kernel
private theorem block_true_8_3 : check16Block true 8 3 = true := by decide +kernel
private theorem block_true_8_4 : check16Block true 8 4 = true := by decide +kernel
private theorem block_true_8_5 : check16Block true 8 5 = true := by decide +kernel
private theorem block_true_8_6 : check16Block true 8 6 = true := by decide +kernel
private theorem block_true_8_7 : check16Block true 8 7 = true := by decide +kernel
private theorem block_true_8_8 : check16Block true 8 8 = true := by decide +kernel
private theorem row_true_8 : check16 true 8 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].all (check16Block true 8) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_8_0, block_true_8_1, block_true_8_2, block_true_8_3,
    block_true_8_4, block_true_8_5, block_true_8_6, block_true_8_7,
    block_true_8_8]

private theorem block_true_9_0 : check16Block true 9 0 = true := by decide +kernel
private theorem block_true_9_1 : check16Block true 9 1 = true := by decide +kernel
private theorem block_true_9_2 : check16Block true 9 2 = true := by decide +kernel
private theorem block_true_9_3 : check16Block true 9 3 = true := by decide +kernel
private theorem block_true_9_4 : check16Block true 9 4 = true := by decide +kernel
private theorem block_true_9_5 : check16Block true 9 5 = true := by decide +kernel
private theorem block_true_9_6 : check16Block true 9 6 = true := by decide +kernel
private theorem block_true_9_7 : check16Block true 9 7 = true := by decide +kernel
private theorem block_true_9_8 : check16Block true 9 8 = true := by decide +kernel
private theorem block_true_9_9 : check16Block true 9 9 = true := by decide +kernel
private theorem row_true_9 : check16 true 9 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].all (check16Block true 9) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_true_9_0, block_true_9_1, block_true_9_2, block_true_9_3,
    block_true_9_4, block_true_9_5, block_true_9_6, block_true_9_7,
    block_true_9_8, block_true_9_9]

private theorem block_false_0_0 : check16Block false 0 0 = true := by decide +kernel
private theorem row_false_0 : check16 false 0 = true := by
  change [0].all (check16Block false 0) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_0_0]

private theorem block_false_1_0 : check16Block false 1 0 = true := by decide +kernel
private theorem block_false_1_1 : check16Block false 1 1 = true := by decide +kernel
private theorem row_false_1 : check16 false 1 = true := by
  change [0, 1].all (check16Block false 1) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_1_0, block_false_1_1]

private theorem block_false_2_0 : check16Block false 2 0 = true := by decide +kernel
private theorem block_false_2_1 : check16Block false 2 1 = true := by decide +kernel
private theorem block_false_2_2 : check16Block false 2 2 = true := by decide +kernel
private theorem row_false_2 : check16 false 2 = true := by
  change [0, 1, 2].all (check16Block false 2) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_2_0, block_false_2_1, block_false_2_2]

private theorem block_false_3_0 : check16Block false 3 0 = true := by decide +kernel
private theorem block_false_3_1 : check16Block false 3 1 = true := by decide +kernel
private theorem block_false_3_2 : check16Block false 3 2 = true := by decide +kernel
private theorem block_false_3_3 : check16Block false 3 3 = true := by decide +kernel
private theorem row_false_3 : check16 false 3 = true := by
  change [0, 1, 2, 3].all (check16Block false 3) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_3_0, block_false_3_1, block_false_3_2, block_false_3_3]

private theorem block_false_4_0 : check16Block false 4 0 = true := by decide +kernel
private theorem block_false_4_1 : check16Block false 4 1 = true := by decide +kernel
private theorem block_false_4_2 : check16Block false 4 2 = true := by decide +kernel
private theorem block_false_4_3 : check16Block false 4 3 = true := by decide +kernel
private theorem block_false_4_4 : check16Block false 4 4 = true := by decide +kernel
private theorem row_false_4 : check16 false 4 = true := by
  change [0, 1, 2, 3, 4].all (check16Block false 4) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_4_0, block_false_4_1, block_false_4_2, block_false_4_3,
    block_false_4_4]

private theorem block_false_5_0 : check16Block false 5 0 = true := by decide +kernel
private theorem block_false_5_1 : check16Block false 5 1 = true := by decide +kernel
private theorem block_false_5_2 : check16Block false 5 2 = true := by decide +kernel
private theorem block_false_5_3 : check16Block false 5 3 = true := by decide +kernel
private theorem block_false_5_4 : check16Block false 5 4 = true := by decide +kernel
private theorem block_false_5_5 : check16Block false 5 5 = true := by decide +kernel
private theorem row_false_5 : check16 false 5 = true := by
  change [0, 1, 2, 3, 4, 5].all (check16Block false 5) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_5_0, block_false_5_1, block_false_5_2, block_false_5_3,
    block_false_5_4, block_false_5_5]

private theorem block_false_6_0 : check16Block false 6 0 = true := by decide +kernel
private theorem block_false_6_1 : check16Block false 6 1 = true := by decide +kernel
private theorem block_false_6_2 : check16Block false 6 2 = true := by decide +kernel
private theorem block_false_6_3 : check16Block false 6 3 = true := by decide +kernel
private theorem block_false_6_4 : check16Block false 6 4 = true := by decide +kernel
private theorem block_false_6_5 : check16Block false 6 5 = true := by decide +kernel
private theorem block_false_6_6 : check16Block false 6 6 = true := by decide +kernel
private theorem row_false_6 : check16 false 6 = true := by
  change [0, 1, 2, 3, 4, 5, 6].all (check16Block false 6) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_6_0, block_false_6_1, block_false_6_2, block_false_6_3,
    block_false_6_4, block_false_6_5, block_false_6_6]

private theorem block_false_7_0 : check16Block false 7 0 = true := by decide +kernel
private theorem block_false_7_1 : check16Block false 7 1 = true := by decide +kernel
private theorem block_false_7_2 : check16Block false 7 2 = true := by decide +kernel
private theorem block_false_7_3 : check16Block false 7 3 = true := by decide +kernel
private theorem block_false_7_4 : check16Block false 7 4 = true := by decide +kernel
private theorem block_false_7_5 : check16Block false 7 5 = true := by decide +kernel
private theorem block_false_7_6 : check16Block false 7 6 = true := by decide +kernel
private theorem block_false_7_7 : check16Block false 7 7 = true := by decide +kernel
private theorem row_false_7 : check16 false 7 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7].all (check16Block false 7) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_7_0, block_false_7_1, block_false_7_2, block_false_7_3,
    block_false_7_4, block_false_7_5, block_false_7_6, block_false_7_7]

private theorem block_false_8_0 : check16Block false 8 0 = true := by decide +kernel
private theorem block_false_8_1 : check16Block false 8 1 = true := by decide +kernel
private theorem block_false_8_2 : check16Block false 8 2 = true := by decide +kernel
private theorem block_false_8_3 : check16Block false 8 3 = true := by decide +kernel
private theorem block_false_8_4 : check16Block false 8 4 = true := by decide +kernel
private theorem block_false_8_5 : check16Block false 8 5 = true := by decide +kernel
private theorem block_false_8_6 : check16Block false 8 6 = true := by decide +kernel
private theorem block_false_8_7 : check16Block false 8 7 = true := by decide +kernel
private theorem block_false_8_8 : check16Block false 8 8 = true := by decide +kernel
private theorem row_false_8 : check16 false 8 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].all (check16Block false 8) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_8_0, block_false_8_1, block_false_8_2, block_false_8_3,
    block_false_8_4, block_false_8_5, block_false_8_6, block_false_8_7,
    block_false_8_8]

private theorem block_false_9_0 : check16Block false 9 0 = true := by decide +kernel
private theorem block_false_9_1 : check16Block false 9 1 = true := by decide +kernel
private theorem block_false_9_2 : check16Block false 9 2 = true := by decide +kernel
private theorem block_false_9_3 : check16Block false 9 3 = true := by decide +kernel
private theorem block_false_9_4 : check16Block false 9 4 = true := by decide +kernel
private theorem block_false_9_5 : check16Block false 9 5 = true := by decide +kernel
private theorem block_false_9_6 : check16Block false 9 6 = true := by decide +kernel
private theorem block_false_9_7 : check16Block false 9 7 = true := by decide +kernel
private theorem block_false_9_8 : check16Block false 9 8 = true := by decide +kernel
private theorem block_false_9_9 : check16Block false 9 9 = true := by decide +kernel
private theorem row_false_9 : check16 false 9 = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].all (check16Block false 9) = true
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    block_false_9_0, block_false_9_1, block_false_9_2, block_false_9_3,
    block_false_9_4, block_false_9_5, block_false_9_6, block_false_9_7,
    block_false_9_8, block_false_9_9]

theorem check16_all (first : Bool) (l : Nat) (hl : l ≤ 9) : check16 first l = true := by
  cases first
  · match l with
    | 0 => exact row_false_0
    | 1 => exact row_false_1
    | 2 => exact row_false_2
    | 3 => exact row_false_3
    | 4 => exact row_false_4
    | 5 => exact row_false_5
    | 6 => exact row_false_6
    | 7 => exact row_false_7
    | 8 => exact row_false_8
    | 9 => exact row_false_9
    | n+10 => omega
  · match l with
    | 0 => exact row_true_0
    | 1 => exact row_true_1
    | 2 => exact row_true_2
    | 3 => exact row_true_3
    | 4 => exact row_true_4
    | 5 => exact row_true_5
    | 6 => exact row_true_6
    | 7 => exact row_true_7
    | 8 => exact row_true_8
    | 9 => exact row_true_9
    | n+10 => omega

#print axioms check16_all
end WarmCore.Intake.Shadow
