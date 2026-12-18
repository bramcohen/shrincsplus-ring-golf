import Uniform2754ChainBinsPolynomial
import Uniform2754SmallWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Uniform2754.Small.Packed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

theorem capUnits (u b : ℕ) : stopUnits u b + liveUnits u b ≤ 96 := by
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  unfold stopUnits liveUnits
  generalize starts u b = x at *
  interval_cases x <;> norm_num

theorem overflowBill (u b : ℕ) (t : ℕ → ℕ) (k m : ℕ) (h : k+m ≤ 28) :
    overflow u b (111/100) (fun j => (t j:ℚ)/U0) k m =
    Uniform2754.Small.Packed.bill (wide (stopUnits u b) (liveUnits u b) k m)
      t (k+m) (16^k*32768^m) U0 := by
  rw [overflowEq,Uniform2754.Small.Packed.bill,sum_div]
  apply sum_congr rfl
  intro i _
  rw [wide_eq (capUnits u b) h,survivalCost]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem highBound {n p q : ℕ} {a : Mass} {d : Denom} {T t : ℕ → ℕ}
    (u b : ℕ) (good : Uniform2754.Small.Packed.block n p q a d T t = true) (hn : n ≤ 28)
    (k : ℕ) (hk : k ≤ n) (m : ℕ) (hm : m ≤ n-k)
    (ha : a k m = wide (stopUnits u b) (liveUnits u b) k m)
    (hd : d k m = 16^k*32768^m) :
    overflow u b (111/100) (fun j => (t j:ℚ)/U0) k m ≤ radii n a d t k m := by
  rw [overflowBill u b t k m (by omega),←ha,←hd]
  exact mass good k hk m hm (by rw [hd];positivity)
#print axioms highBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
