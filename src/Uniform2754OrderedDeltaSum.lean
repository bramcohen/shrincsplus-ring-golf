import Uniform2754OrderedDeltaRoute
import Uniform2754OrderedDeltaTicks

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


namespace EarlyAllowance

def charge (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  ((ticks k n j m : ℚ) / 2^20) / weightBy fineDest k (n-1)

theorem charge_nn (k : Fin 3) (n j : ℕ) (m : Fin 9) : 0 ≤ charge k n j m :=
  by unfold charge; exact div_nonneg (by positivity) (weightBy_nonneg ..)

theorem charge_eq {k : Fin 3} {e : ℕ} (h : AtBy fineDest k e) (j : ℕ) (m : Fin 9) :
    weightBy fineDest k e * charge k (e+1) j m = (ticks k (e+1) j m : ℚ) / 2^20 := by
  rw [charge, Nat.add_sub_cancel, mul_div_cancel₀ _ (endpoint_pos h).ne']

theorem total_le : deltaTotal charge ≤ (993375 : ℚ)/2^20 := by
  suffices deltaTotal charge ≤ (total : ℚ)/2^20 by simpa only [sum_eq, Nat.cast_ofNat] using this
  unfold deltaTotal total
  simp only [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
  split
  · rename_i h
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun m _ => (charge_eq h j m).le
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem within : deltaTotal charge ≤ 1 :=
  total_le.trans (by norm_num)

#print axioms within
end EarlyAllowance
end
end Uniform2754.PriceBridge.OrderedReserve
