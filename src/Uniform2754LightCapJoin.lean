import Uniform2754LightFitStripSum
import Uniform2754LightCapBlock

/-! UNTESTED. The `receiptCheck` premise from three independent block ceilings and their total: the initial cap, the early block of loads four through
nineteen and the late block of loads twenty through twenty eight, each bounded by its own ceiling, with the ceiling total at most the budget. No
per load evidence is re-evaluated. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. `receiptCheck c = true` from the three block ceilings. -/
theorem receiptCheck_of_blocks (c : Nat → Nat) (c0 E L : Nat) (h0 : c 3 ≤ c0) (hE : earlyBlock c ≤ E) (hL : lateBlock c ≤ L)
    (htotal : c0 + E + L ≤ 117578906000) : receiptCheck c = true := by
  rw [receiptCheck_blocks]
  apply decide_eq_true
  omega

/-- UNTESTED. The early block bounded by per-load ceilings on loads four through nineteen. -/
theorem earlyBlock_le (c ce : Nat → Nat) (E : Nat) (h : ∀ q, 4 ≤ q → q ≤ 19 → c q ≤ ce q)
    (hs : sumTo (fun j => ce (4+j)) 16 ≤ E) : earlyBlock c ≤ E := by
  unfold earlyBlock
  refine Nat.le_trans (sumTo_le_sumTo _ _ 16 ?_) hs
  intro j hj
  exact h (4+j) (by omega) (by omega)

/-- UNTESTED. The late block bounded by per-load ceilings on loads twenty through twenty eight. -/
theorem lateBlock_le (c cl : Nat → Nat) (L : Nat) (h : ∀ q, 20 ≤ q → q ≤ 28 → c q ≤ cl q)
    (hs : sumTo (fun j => cl (20+j)) 9 ≤ L) : lateBlock c ≤ L := by
  unfold lateBlock
  refine Nat.le_trans (sumTo_le_sumTo _ _ 9 ?_) hs
  intro j hj
  exact h (20+j) (by omega) (by omega)

#print axioms receiptCheck_of_blocks
#print axioms earlyBlock_le
#print axioms lateBlock_le
end Uniform2754.LightNumericBill
