import LateDirectTables
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false


theorem row5_0_false :
    every (fun l => column detailTable 5 0 l false) 11 = true := by decide +kernel

theorem row5_0_true :
    every (fun l => column detailTable 5 0 l true) 11 = true := by decide +kernel

theorem row5_1_false :
    every (fun l => column detailTable 5 1 l false) 10 = true := by decide +kernel

theorem row5_1_true :
    every (fun l => column detailTable 5 1 l true) 10 = true := by decide +kernel

theorem row5_2_false :
    every (fun l => column detailTable 5 2 l false) 9 = true := by decide +kernel

theorem row5_2_true :
    every (fun l => column detailTable 5 2 l true) 9 = true := by decide +kernel

theorem row5_3_false :
    every (fun l => column detailTable 5 3 l false) 8 = true := by decide +kernel

theorem row5_3_true :
    every (fun l => column detailTable 5 3 l true) 8 = true := by decide +kernel

theorem row5_4_false :
    every (fun l => column detailTable 5 4 l false) 7 = true := by decide +kernel

theorem row5_4_true :
    every (fun l => column detailTable 5 4 l true) 7 = true := by decide +kernel

theorem row5_5_false :
    every (fun l => column detailTable 5 5 l false) 6 = true := by decide +kernel

theorem row5_5_true :
    every (fun l => column detailTable 5 5 l true) 6 = true := by decide +kernel

theorem row5_6_false :
    every (fun l => column detailTable 5 6 l false) 5 = true := by decide +kernel

theorem row5_6_true :
    every (fun l => column detailTable 5 6 l true) 5 = true := by decide +kernel

theorem row5_7_false :
    every (fun l => column detailTable 5 7 l false) 4 = true := by decide +kernel

theorem row5_7_true :
    every (fun l => column detailTable 5 7 l true) 4 = true := by decide +kernel

theorem row5_8_false :
    every (fun l => column detailTable 5 8 l false) 3 = true := by decide +kernel

theorem row5_8_true :
    every (fun l => column detailTable 5 8 l true) 3 = true := by decide +kernel

theorem row5_9_false :
    every (fun l => column detailTable 5 9 l false) 2 = true := by decide +kernel

theorem row5_9_true :
    every (fun l => column detailTable 5 9 l true) 2 = true := by decide +kernel

theorem row5_10_false :
    every (fun l => column detailTable 5 10 l false) 1 = true := by decide +kernel

theorem row5_10_true :
    every (fun l => column detailTable 5 10 l true) 1 = true := by decide +kernel

theorem rows5 (e l : Nat) (h : e+l ≤ 10) (i : Bool) :
    column detailTable 5 e l i = true := by
  match e with
  | 0 =>
    cases i
    · exact every_ok row5_0_false l (by omega)
    · exact every_ok row5_0_true l (by omega)
  | 1 =>
    cases i
    · exact every_ok row5_1_false l (by omega)
    · exact every_ok row5_1_true l (by omega)
  | 2 =>
    cases i
    · exact every_ok row5_2_false l (by omega)
    · exact every_ok row5_2_true l (by omega)
  | 3 =>
    cases i
    · exact every_ok row5_3_false l (by omega)
    · exact every_ok row5_3_true l (by omega)
  | 4 =>
    cases i
    · exact every_ok row5_4_false l (by omega)
    · exact every_ok row5_4_true l (by omega)
  | 5 =>
    cases i
    · exact every_ok row5_5_false l (by omega)
    · exact every_ok row5_5_true l (by omega)
  | 6 =>
    cases i
    · exact every_ok row5_6_false l (by omega)
    · exact every_ok row5_6_true l (by omega)
  | 7 =>
    cases i
    · exact every_ok row5_7_false l (by omega)
    · exact every_ok row5_7_true l (by omega)
  | 8 =>
    cases i
    · exact every_ok row5_8_false l (by omega)
    · exact every_ok row5_8_true l (by omega)
  | 9 =>
    cases i
    · exact every_ok row5_9_false l (by omega)
    · exact every_ok row5_9_true l (by omega)
  | 10 =>
    cases i
    · exact every_ok row5_10_false l (by omega)
    · exact every_ok row5_10_true l (by omega)
  | n+11 => omega

end Uniform2754.LateProduct.Fast.Bank
