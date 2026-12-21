import Uniform2754LightSlotGridBridge
import Uniform2754LightSlotRuns
import Uniform2754LightTriEncode
import Uniform2754LightPackedProfiles

/-! UNTESTED. Reverse the 81-term convolution sum so that it visits
arrival lanes in order. Only the lower triangle contributes. -/
namespace Uniform2754.LightSlotGrid
open Finset Uniform2754.LightSlotRuns Uniform2754.LightTriEncode
open Uniform2754.LightPackedProfiles Uniform2754.LightKronecker
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord)
set_option maxHeartbeats 2000000

theorem run_conv (M m : ℕ) (hm : m < M) (c : ℕ → ℕ) (hc : ∀ i, 81 ≤ i → c i = 0)
    (a : ℕ → ℕ → ℕ) :
    conv c (runDigits M a) (80+81*m) = ∑ j ∈ range 81, c (80-j) * a m j := by
  rw [conv_profile 81 M (by decide) c _ hc m hm, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have eq : 81-1-(81-1-j) = j := by omega
  rw [eq, runDigits, if_pos (by omega), show (81*m+j)/81 = m by omega,
    show (81*m+j)%81 = j by omega]

theorem dot_incoming (u b : ℕ) (w : Window) (c : ℕ → ℕ)
    (hc : slotCount (groups w u b 16) ≤ 16) :
    (∑ j ∈ range 81, c (80-j) * lanes (rates (groups w u b 16)) j) =
      ∑ n ∈ range 9, ∑ e ∈ range (n+1),
        c (80-(9*n+e)) * incomingWord u b 16 w (e+17*(n-e)) := by
  rw [show (81:ℕ) = 9*9 from rfl, flatten9]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  let term := fun e => c (80-(9*n+e)) * lanes (rates (groups w u b 16)) (9*n+e)
  have trim : (∑ e ∈ range (n+1), term e) = ∑ e ∈ range 9, term e := by
    refine sum_subset (range_mono (by omega : n+1 ≤ 9)) ?_
    intro e he outside
    have he' := mem_range.mp he
    have hne : ¬ e < n+1 := fun h => outside (mem_range.mpr h)
    unfold term
    rw [lanes, if_neg (by omega), mul_zero]
  change (∑ e ∈ range 9, term e) = _
  rw [← trim]
  refine sum_congr rfl fun e he => ?_
  unfold term
  rw [grid_incoming u b w hc n e hn' (Nat.le_of_lt_succ (mem_range.mp he))]

theorem conv_incoming (M m u b : ℕ) (hm : m < M) (ws : ℕ → Window)
    (c : ℕ → ℕ) (hc : ∀ i, 81 ≤ i → c i = 0)
    (size : slotCount (groups (ws m) u b 16) ≤ 16) :
    conv c (runDigits M (fun i => lanes (rates (groups (ws i) u b 16)))) (80+81*m) =
      ∑ n ∈ range 9, ∑ e ∈ range (n+1),
        c (80-(9*n+e)) * incomingWord u b 16 (ws m) (e+17*(n-e)) := by
  rw [run_conv M m hm c hc]
  exact dot_incoming u b (ws m) c size

#print axioms conv_incoming
end Uniform2754.LightSlotGrid
