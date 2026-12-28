import LateDirectSlice
import LateDirectBankFine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open Finset _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1600000

theorem total_eq_run (F : ℕ → ℕ) (N : ℕ) : Bank.Run.total F N = total F N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Bank.Run.succ, total, ih]

theorem product_eq_run (T : Bank.Table) (f k e l : ℕ) (i : Bool) (G : Gain) :
    Bank.Run.product T f k e l i G = product T f k e l i G := by
  unfold Bank.Run.product
  have add (x y : ℕ) : Nat.add x y = x+y := rfl
  simp only [add,Bank.Run.slice_eq,total_eq_run,product,pair,times_eq,total_eq,sum_add_distrib]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
