import LateDirectTables
import LateDirectBankRows

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxRecDepth 65000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 2000000
set_option Elab.async false


theorem row4_0_false :
    every (fun l => column detailTable 4 0 l false) 11 = true := by decide +kernel

theorem row4_0_true :
    every (fun l => column detailTable 4 0 l true) 11 = true := by decide +kernel

theorem row4_1_false :
    every (fun l => column detailTable 4 1 l false) 10 = true := by decide +kernel

theorem row4_1_true :
    every (fun l => column detailTable 4 1 l true) 10 = true := by decide +kernel

theorem row4_2_false :
    every (fun l => column detailTable 4 2 l false) 9 = true := by decide +kernel

theorem row4_2_true :
    every (fun l => column detailTable 4 2 l true) 9 = true := by decide +kernel

theorem row4_3_false :
    every (fun l => column detailTable 4 3 l false) 8 = true := by decide +kernel

theorem row4_3_true :
    every (fun l => column detailTable 4 3 l true) 8 = true := by decide +kernel

theorem row4_4_false :
    every (fun l => column detailTable 4 4 l false) 7 = true := by decide +kernel

theorem row4_4_true :
    every (fun l => column detailTable 4 4 l true) 7 = true := by decide +kernel

theorem row4_5_false :
    every (fun l => column detailTable 4 5 l false) 6 = true := by decide +kernel

theorem row4_5_true :
    every (fun l => column detailTable 4 5 l true) 6 = true := by decide +kernel

theorem row4_6_false :
    every (fun l => column detailTable 4 6 l false) 5 = true := by decide +kernel

theorem row4_6_true :
    every (fun l => column detailTable 4 6 l true) 5 = true := by decide +kernel

theorem row4_7_false :
    every (fun l => column detailTable 4 7 l false) 4 = true := by decide +kernel

theorem row4_7_true :
    every (fun l => column detailTable 4 7 l true) 4 = true := by decide +kernel

theorem row4_8_false :
    every (fun l => column detailTable 4 8 l false) 3 = true := by decide +kernel

theorem row4_8_true :
    every (fun l => column detailTable 4 8 l true) 3 = true := by decide +kernel

theorem row4_9_false :
    every (fun l => column detailTable 4 9 l false) 2 = true := by decide +kernel

theorem row4_9_true :
    every (fun l => column detailTable 4 9 l true) 2 = true := by decide +kernel

theorem row4_10_false :
    every (fun l => column detailTable 4 10 l false) 1 = true := by decide +kernel

theorem row4_10_true :
    every (fun l => column detailTable 4 10 l true) 1 = true := by decide +kernel

theorem rows4 (e l : Nat) (h : e+l ≤ 10) (i : Bool) :
    column detailTable 4 e l i = true := by
  match e with
  | 0 =>
    cases i
    · exact every_ok row4_0_false l (by omega)
    · exact every_ok row4_0_true l (by omega)
  | 1 =>
    cases i
    · exact every_ok row4_1_false l (by omega)
    · exact every_ok row4_1_true l (by omega)
  | 2 =>
    cases i
    · exact every_ok row4_2_false l (by omega)
    · exact every_ok row4_2_true l (by omega)
  | 3 =>
    cases i
    · exact every_ok row4_3_false l (by omega)
    · exact every_ok row4_3_true l (by omega)
  | 4 =>
    cases i
    · exact every_ok row4_4_false l (by omega)
    · exact every_ok row4_4_true l (by omega)
  | 5 =>
    cases i
    · exact every_ok row4_5_false l (by omega)
    · exact every_ok row4_5_true l (by omega)
  | 6 =>
    cases i
    · exact every_ok row4_6_false l (by omega)
    · exact every_ok row4_6_true l (by omega)
  | 7 =>
    cases i
    · exact every_ok row4_7_false l (by omega)
    · exact every_ok row4_7_true l (by omega)
  | 8 =>
    cases i
    · exact every_ok row4_8_false l (by omega)
    · exact every_ok row4_8_true l (by omega)
  | 9 =>
    cases i
    · exact every_ok row4_9_false l (by omega)
    · exact every_ok row4_9_true l (by omega)
  | 10 =>
    cases i
    · exact every_ok row4_10_false l (by omega)
    · exact every_ok row4_10_true l (by omega)
  | n+11 => omega

end Uniform2754.LateProduct.Fast.Bank
