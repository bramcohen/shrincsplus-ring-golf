import LateDirectTables
import LateDirectIdle
import LateDirectBankSums

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false

theorem sum3_0_false :
    (Sums.test poolTable 3 0 false false &&
     Sums.test poolTable 3 0 false true) = true := by decide +kernel

theorem sum3_0_true :
    (Sums.test poolTable 3 0 true false &&
     Sums.test poolTable 3 0 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_1_false :
    (Sums.test poolTable 3 1 false false &&
     Sums.test poolTable 3 1 false true) = true := by decide +kernel

theorem sum3_1_true :
    (Sums.test poolTable 3 1 true false &&
     Sums.test poolTable 3 1 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_2_false :
    (Sums.test poolTable 3 2 false false &&
     Sums.test poolTable 3 2 false true) = true := by decide +kernel

theorem sum3_2_true :
    (Sums.test poolTable 3 2 true false &&
     Sums.test poolTable 3 2 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_3_false :
    (Sums.test poolTable 3 3 false false &&
     Sums.test poolTable 3 3 false true) = true := by decide +kernel

theorem sum3_3_true :
    (Sums.test poolTable 3 3 true false &&
     Sums.test poolTable 3 3 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_4_false :
    (Sums.test poolTable 3 4 false false &&
     Sums.test poolTable 3 4 false true) = true := by decide +kernel

theorem sum3_4_true :
    (Sums.test poolTable 3 4 true false &&
     Sums.test poolTable 3 4 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_5_false :
    (Sums.test poolTable 3 5 false false &&
     Sums.test poolTable 3 5 false true) = true := by decide +kernel

theorem sum3_5_true :
    (Sums.test poolTable 3 5 true false &&
     Sums.test poolTable 3 5 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_6_false :
    (Sums.test poolTable 3 6 false false &&
     Sums.test poolTable 3 6 false true) = true := by decide +kernel

theorem sum3_6_true :
    (Sums.test poolTable 3 6 true false &&
     Sums.test poolTable 3 6 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_7_false :
    (Sums.test poolTable 3 7 false false &&
     Sums.test poolTable 3 7 false true) = true := by decide +kernel

theorem sum3_7_true :
    (Sums.test poolTable 3 7 true false &&
     Sums.test poolTable 3 7 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_8_false :
    (Sums.test poolTable 3 8 false false &&
     Sums.test poolTable 3 8 false true) = true := by decide +kernel

theorem sum3_8_true :
    (Sums.test poolTable 3 8 true false &&
     Sums.test poolTable 3 8 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_9_false :
    (Sums.test poolTable 3 9 false false &&
     Sums.test poolTable 3 9 false true) = true := by decide +kernel

theorem sum3_9_true :
    (Sums.test poolTable 3 9 true false &&
     Sums.test poolTable 3 9 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_10_false :
    (Sums.test poolTable 3 10 false false &&
     Sums.test poolTable 3 10 false true) = true := by decide +kernel

theorem sum3_10_true :
    (Sums.test poolTable 3 10 true false &&
     Sums.test poolTable 3 10 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_11_false :
    (Sums.test poolTable 3 11 false false &&
     Sums.test poolTable 3 11 false true) = true := by decide +kernel

theorem sum3_11_true :
    (Sums.test poolTable 3 11 true false &&
     Sums.test poolTable 3 11 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_12_false :
    (Sums.test poolTable 3 12 false false &&
     Sums.test poolTable 3 12 false true) = true := by decide +kernel

theorem sum3_12_true :
    (Sums.test poolTable 3 12 true false &&
     Sums.test poolTable 3 12 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_13_false :
    (Sums.test poolTable 3 13 false false &&
     Sums.test poolTable 3 13 false true) = true := by decide +kernel

theorem sum3_13_true :
    (Sums.test poolTable 3 13 true false &&
     Sums.test poolTable 3 13 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_14_false :
    (Sums.test poolTable 3 14 false false &&
     Sums.test poolTable 3 14 false true) = true := by decide +kernel

theorem sum3_14_true :
    (Sums.test poolTable 3 14 true false &&
     Sums.test poolTable 3 14 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_15_false :
    (Sums.test poolTable 3 15 false false &&
     Sums.test poolTable 3 15 false true) = true := by decide +kernel

theorem sum3_15_true :
    (Sums.test poolTable 3 15 true false &&
     Sums.test poolTable 3 15 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_16_false :
    (Sums.test poolTable 3 16 false false &&
     Sums.test poolTable 3 16 false true) = true := by decide +kernel

theorem sum3_16_true :
    (Sums.test poolTable 3 16 true false &&
     Sums.test poolTable 3 16 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_17_false :
    (Sums.test poolTable 3 17 false false &&
     Sums.test poolTable 3 17 false true) = true := by decide +kernel

theorem sum3_17_true :
    (Sums.test poolTable 3 17 true false &&
     Sums.test poolTable 3 17 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_18_false :
    (Sums.test poolTable 3 18 false false &&
     Sums.test poolTable 3 18 false true) = true := by decide +kernel

theorem sum3_18_true :
    (Sums.test poolTable 3 18 true false &&
     Sums.test poolTable 3 18 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_19_false :
    (Sums.test poolTable 3 19 false false &&
     Sums.test poolTable 3 19 false true) = true := by decide +kernel

theorem sum3_19_true :
    (Sums.test poolTable 3 19 true false &&
     Sums.test poolTable 3 19 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_20_false :
    (Sums.test poolTable 3 20 false false &&
     Sums.test poolTable 3 20 false true) = true := by decide +kernel

theorem sum3_20_true :
    (Sums.test poolTable 3 20 true false &&
     Sums.test poolTable 3 20 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_21_false :
    (Sums.test poolTable 3 21 false false &&
     Sums.test poolTable 3 21 false true) = true := by decide +kernel

theorem sum3_21_true :
    (Sums.test poolTable 3 21 true false &&
     Sums.test poolTable 3 21 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_22_false :
    (Sums.test poolTable 3 22 false false &&
     Sums.test poolTable 3 22 false true) = true := by decide +kernel

theorem sum3_22_true :
    (Sums.test poolTable 3 22 true false &&
     Sums.test poolTable 3 22 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_23_false :
    (Sums.test poolTable 3 23 false false &&
     Sums.test poolTable 3 23 false true) = true := by decide +kernel

theorem sum3_23_true :
    (Sums.test poolTable 3 23 true false &&
     Sums.test poolTable 3 23 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_24_false :
    (Sums.test poolTable 3 24 false false &&
     Sums.test poolTable 3 24 false true) = true := by decide +kernel

theorem sum3_24_true :
    (Sums.test poolTable 3 24 true false &&
     Sums.test poolTable 3 24 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_25_false :
    (Sums.test poolTable 3 25 false false &&
     Sums.test poolTable 3 25 false true) = true := by decide +kernel

theorem sum3_25_true :
    (Sums.test poolTable 3 25 true false &&
     Sums.test poolTable 3 25 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_26_false :
    (Sums.test poolTable 3 26 false false &&
     Sums.test poolTable 3 26 false true) = true := by decide +kernel

theorem sum3_26_true :
    (Sums.test poolTable 3 26 true false &&
     Sums.test poolTable 3 26 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_27_false :
    (Sums.test poolTable 3 27 false false &&
     Sums.test poolTable 3 27 false true) = true := by decide +kernel

theorem sum3_27_true :
    (Sums.test poolTable 3 27 true false &&
     Sums.test poolTable 3 27 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sum3_28_false :
    (Sums.test poolTable 3 28 false false &&
     Sums.test poolTable 3 28 false true) = true := by decide +kernel

theorem sum3_28_true :
    (Sums.test poolTable 3 28 true false &&
     Sums.test poolTable 3 28 true true) = true := by
  rw [Bool.and_eq_true]
  exact ⟨Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _,
    Idle.pooled _ (by decide : 1 ≤ 3 ∧ 3 ≤ 3) _ _⟩

theorem sums3 (d : Nat) (h : d ≤ 28) (i o : Bool) :
    Sums.test poolTable 3 d i o = true := by
  have select (a b : Bool) (ok : (a && b) = true) : (if o then b else a) = true := by
    rw [Bool.and_eq_true] at ok
    cases o
    · exact ok.1
    exact ok.2
  have both : (Sums.test poolTable 3 d i false && Sums.test poolTable 3 d i true) = true := by
    match d with
    | 0 =>
      cases i
      · exact sum3_0_false
      · exact sum3_0_true
    | 1 =>
      cases i
      · exact sum3_1_false
      · exact sum3_1_true
    | 2 =>
      cases i
      · exact sum3_2_false
      · exact sum3_2_true
    | 3 =>
      cases i
      · exact sum3_3_false
      · exact sum3_3_true
    | 4 =>
      cases i
      · exact sum3_4_false
      · exact sum3_4_true
    | 5 =>
      cases i
      · exact sum3_5_false
      · exact sum3_5_true
    | 6 =>
      cases i
      · exact sum3_6_false
      · exact sum3_6_true
    | 7 =>
      cases i
      · exact sum3_7_false
      · exact sum3_7_true
    | 8 =>
      cases i
      · exact sum3_8_false
      · exact sum3_8_true
    | 9 =>
      cases i
      · exact sum3_9_false
      · exact sum3_9_true
    | 10 =>
      cases i
      · exact sum3_10_false
      · exact sum3_10_true
    | 11 =>
      cases i
      · exact sum3_11_false
      · exact sum3_11_true
    | 12 =>
      cases i
      · exact sum3_12_false
      · exact sum3_12_true
    | 13 =>
      cases i
      · exact sum3_13_false
      · exact sum3_13_true
    | 14 =>
      cases i
      · exact sum3_14_false
      · exact sum3_14_true
    | 15 =>
      cases i
      · exact sum3_15_false
      · exact sum3_15_true
    | 16 =>
      cases i
      · exact sum3_16_false
      · exact sum3_16_true
    | 17 =>
      cases i
      · exact sum3_17_false
      · exact sum3_17_true
    | 18 =>
      cases i
      · exact sum3_18_false
      · exact sum3_18_true
    | 19 =>
      cases i
      · exact sum3_19_false
      · exact sum3_19_true
    | 20 =>
      cases i
      · exact sum3_20_false
      · exact sum3_20_true
    | 21 =>
      cases i
      · exact sum3_21_false
      · exact sum3_21_true
    | 22 =>
      cases i
      · exact sum3_22_false
      · exact sum3_22_true
    | 23 =>
      cases i
      · exact sum3_23_false
      · exact sum3_23_true
    | 24 =>
      cases i
      · exact sum3_24_false
      · exact sum3_24_true
    | 25 =>
      cases i
      · exact sum3_25_false
      · exact sum3_25_true
    | 26 =>
      cases i
      · exact sum3_26_false
      · exact sum3_26_true
    | 27 =>
      cases i
      · exact sum3_27_false
      · exact sum3_27_true
    | 28 =>
      cases i
      · exact sum3_28_false
      · exact sum3_28_true
    | n+29 => omega
  have picked := select _ _ both
  cases o <;> exact picked

end Uniform2754.LateProduct.Fast.Bank
