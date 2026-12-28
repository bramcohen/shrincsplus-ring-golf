import LateDirectTables
import LateDirectIdle
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false


theorem row2_0_false :
    every (fun l => column detailTable 2 0 l false) 11 = true := by decide +kernel

theorem row2_0_true :
    every (fun l => column detailTable 2 0 l true) 11 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 0 l) _

theorem row2_1_false :
    every (fun l => column detailTable 2 1 l false) 10 = true := by decide +kernel

theorem row2_1_true :
    every (fun l => column detailTable 2 1 l true) 10 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 1 l) _

theorem row2_2_false :
    every (fun l => column detailTable 2 2 l false) 9 = true := by decide +kernel

theorem row2_2_true :
    every (fun l => column detailTable 2 2 l true) 9 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 2 l) _

theorem row2_3_false :
    every (fun l => column detailTable 2 3 l false) 8 = true := by decide +kernel

theorem row2_3_true :
    every (fun l => column detailTable 2 3 l true) 8 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 3 l) _

theorem row2_4_false :
    every (fun l => column detailTable 2 4 l false) 7 = true := by decide +kernel

theorem row2_4_true :
    every (fun l => column detailTable 2 4 l true) 7 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 4 l) _

theorem row2_5_false :
    every (fun l => column detailTable 2 5 l false) 6 = true := by decide +kernel

theorem row2_5_true :
    every (fun l => column detailTable 2 5 l true) 6 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 5 l) _

theorem row2_6_false :
    every (fun l => column detailTable 2 6 l false) 5 = true := by decide +kernel

theorem row2_6_true :
    every (fun l => column detailTable 2 6 l true) 5 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 6 l) _

theorem row2_7_false :
    every (fun l => column detailTable 2 7 l false) 4 = true := by decide +kernel

theorem row2_7_true :
    every (fun l => column detailTable 2 7 l true) 4 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 7 l) _

theorem row2_8_false :
    every (fun l => column detailTable 2 8 l false) 3 = true := by decide +kernel

theorem row2_8_true :
    every (fun l => column detailTable 2 8 l true) 3 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 8 l) _

theorem row2_9_false :
    every (fun l => column detailTable 2 9 l false) 2 = true := by decide +kernel

theorem row2_9_true :
    every (fun l => column detailTable 2 9 l true) 2 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 9 l) _

theorem row2_10_false :
    every (fun l => column detailTable 2 10 l false) 1 = true := by decide +kernel

theorem row2_10_true :
    every (fun l => column detailTable 2 10 l true) 1 = true :=
  Idle.passes _ (fun l => Idle.prefixTest _ (by decide : 1 ≤ 2 ∧ 2 ≤ 3) 10 l) _

theorem rows2 (e l : Nat) (h : e+l ≤ 10) (i : Bool) :
    column detailTable 2 e l i = true := by
  match e with
  | 0 =>
    cases i
    · exact every_ok row2_0_false l (by omega)
    · exact every_ok row2_0_true l (by omega)
  | 1 =>
    cases i
    · exact every_ok row2_1_false l (by omega)
    · exact every_ok row2_1_true l (by omega)
  | 2 =>
    cases i
    · exact every_ok row2_2_false l (by omega)
    · exact every_ok row2_2_true l (by omega)
  | 3 =>
    cases i
    · exact every_ok row2_3_false l (by omega)
    · exact every_ok row2_3_true l (by omega)
  | 4 =>
    cases i
    · exact every_ok row2_4_false l (by omega)
    · exact every_ok row2_4_true l (by omega)
  | 5 =>
    cases i
    · exact every_ok row2_5_false l (by omega)
    · exact every_ok row2_5_true l (by omega)
  | 6 =>
    cases i
    · exact every_ok row2_6_false l (by omega)
    · exact every_ok row2_6_true l (by omega)
  | 7 =>
    cases i
    · exact every_ok row2_7_false l (by omega)
    · exact every_ok row2_7_true l (by omega)
  | 8 =>
    cases i
    · exact every_ok row2_8_false l (by omega)
    · exact every_ok row2_8_true l (by omega)
  | 9 =>
    cases i
    · exact every_ok row2_9_false l (by omega)
    · exact every_ok row2_9_true l (by omega)
  | 10 =>
    cases i
    · exact every_ok row2_10_false l (by omega)
    · exact every_ok row2_10_true l (by omega)
  | n+11 => omega

end Uniform2754.LateProduct.Fast.Bank
