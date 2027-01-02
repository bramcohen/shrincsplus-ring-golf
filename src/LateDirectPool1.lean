import LateDirectTables
import LateDirectIdle
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

private abbrev T (k : Nat) (i : Bool) := (Sums.test poolTable 1 k i false && Sums.test poolTable 1 k i true) = true
private theorem pT (k : Nat) : T k true := by
  rw [T, Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 1 ∧ 1 ≤ 3) _ _, Idle.pooled _ (by decide : 1 ≤ 1 ∧ 1 ≤ 3) _ _⟩

theorem sum1_0_false : T 0 false := by decide +kernel

theorem sum1_0_true : T 0 true := pT 0

theorem sum1_1_false : T 1 false := by decide +kernel

theorem sum1_1_true : T 1 true := pT 1

theorem sum1_2_false : T 2 false := by decide +kernel

theorem sum1_2_true : T 2 true := pT 2

theorem sum1_3_false : T 3 false := by decide +kernel

theorem sum1_3_true : T 3 true := pT 3

theorem sum1_4_false : T 4 false := by decide +kernel

theorem sum1_4_true : T 4 true := pT 4

theorem sum1_5_false : T 5 false := by decide +kernel

theorem sum1_5_true : T 5 true := pT 5

theorem sum1_6_false : T 6 false := by decide +kernel

theorem sum1_6_true : T 6 true := pT 6

theorem sum1_7_false : T 7 false := by decide +kernel

theorem sum1_7_true : T 7 true := pT 7

theorem sum1_8_false : T 8 false := by decide +kernel

theorem sum1_8_true : T 8 true := pT 8

theorem sum1_9_false : T 9 false := by decide +kernel

theorem sum1_9_true : T 9 true := pT 9

theorem sum1_10_false : T 10 false := by decide +kernel

theorem sum1_10_true : T 10 true := pT 10

theorem sum1_11_false : T 11 false := by decide +kernel

theorem sum1_11_true : T 11 true := pT 11

theorem sum1_12_false : T 12 false := by decide +kernel

theorem sum1_12_true : T 12 true := pT 12

theorem sum1_13_false : T 13 false := by decide +kernel

theorem sum1_13_true : T 13 true := pT 13

theorem sum1_14_false : T 14 false := by decide +kernel

theorem sum1_14_true : T 14 true := pT 14

theorem sum1_15_false : T 15 false := by decide +kernel

theorem sum1_15_true : T 15 true := pT 15

theorem sum1_16_false : T 16 false := by decide +kernel

theorem sum1_16_true : T 16 true := pT 16

theorem sum1_17_false : T 17 false := by decide +kernel

theorem sum1_17_true : T 17 true := pT 17

theorem sum1_18_false : T 18 false := by decide +kernel

theorem sum1_18_true : T 18 true := pT 18

theorem sum1_19_false : T 19 false := by decide +kernel

theorem sum1_19_true : T 19 true := pT 19

theorem sum1_20_false : T 20 false := by decide +kernel

theorem sum1_20_true : T 20 true := pT 20

theorem sum1_21_false : T 21 false := by decide +kernel

theorem sum1_21_true : T 21 true := pT 21

theorem sum1_22_false : T 22 false := by decide +kernel

theorem sum1_22_true : T 22 true := pT 22

theorem sum1_23_false : T 23 false := by decide +kernel

theorem sum1_23_true : T 23 true := pT 23

theorem sum1_24_false : T 24 false := by decide +kernel

theorem sum1_24_true : T 24 true := pT 24

theorem sum1_25_false : T 25 false := by decide +kernel

theorem sum1_25_true : T 25 true := pT 25

theorem sum1_26_false : T 26 false := by decide +kernel

theorem sum1_26_true : T 26 true := pT 26

theorem sum1_27_false : T 27 false := by decide +kernel

theorem sum1_27_true : T 27 true := pT 27

theorem sum1_28_false : T 28 false := by decide +kernel

theorem sum1_28_true : T 28 true := pT 28

theorem sums1 (d : Nat) (h : d ≤ 28) (i o : Bool) :
    Sums.test poolTable 1 d i o = true := by
  have select (a b : Bool) (ok : (a && b) = true) : (if o then b else a) = true := by
    rw [Bool.and_eq_true] at ok
    cases o
    · exact ok.1
    exact ok.2
  have both : (Sums.test poolTable 1 d i false && Sums.test poolTable 1 d i true) = true := by
    match d with
    | 0 =>
      cases i
      · exact sum1_0_false
      · exact sum1_0_true
    | 1 =>
      cases i
      · exact sum1_1_false
      · exact sum1_1_true
    | 2 =>
      cases i
      · exact sum1_2_false
      · exact sum1_2_true
    | 3 =>
      cases i
      · exact sum1_3_false
      · exact sum1_3_true
    | 4 =>
      cases i
      · exact sum1_4_false
      · exact sum1_4_true
    | 5 =>
      cases i
      · exact sum1_5_false
      · exact sum1_5_true
    | 6 =>
      cases i
      · exact sum1_6_false
      · exact sum1_6_true
    | 7 =>
      cases i
      · exact sum1_7_false
      · exact sum1_7_true
    | 8 =>
      cases i
      · exact sum1_8_false
      · exact sum1_8_true
    | 9 =>
      cases i
      · exact sum1_9_false
      · exact sum1_9_true
    | 10 =>
      cases i
      · exact sum1_10_false
      · exact sum1_10_true
    | 11 =>
      cases i
      · exact sum1_11_false
      · exact sum1_11_true
    | 12 =>
      cases i
      · exact sum1_12_false
      · exact sum1_12_true
    | 13 =>
      cases i
      · exact sum1_13_false
      · exact sum1_13_true
    | 14 =>
      cases i
      · exact sum1_14_false
      · exact sum1_14_true
    | 15 =>
      cases i
      · exact sum1_15_false
      · exact sum1_15_true
    | 16 =>
      cases i
      · exact sum1_16_false
      · exact sum1_16_true
    | 17 =>
      cases i
      · exact sum1_17_false
      · exact sum1_17_true
    | 18 =>
      cases i
      · exact sum1_18_false
      · exact sum1_18_true
    | 19 =>
      cases i
      · exact sum1_19_false
      · exact sum1_19_true
    | 20 =>
      cases i
      · exact sum1_20_false
      · exact sum1_20_true
    | 21 =>
      cases i
      · exact sum1_21_false
      · exact sum1_21_true
    | 22 =>
      cases i
      · exact sum1_22_false
      · exact sum1_22_true
    | 23 =>
      cases i
      · exact sum1_23_false
      · exact sum1_23_true
    | 24 =>
      cases i
      · exact sum1_24_false
      · exact sum1_24_true
    | 25 =>
      cases i
      · exact sum1_25_false
      · exact sum1_25_true
    | 26 =>
      cases i
      · exact sum1_26_false
      · exact sum1_26_true
    | 27 =>
      cases i
      · exact sum1_27_false
      · exact sum1_27_true
    | 28 =>
      cases i
      · exact sum1_28_false
      · exact sum1_28_true
    | n+29 => omega
  have picked := select _ _ both
  cases o <;> exact picked

end Uniform2754.LateProduct.Fast.Bank
