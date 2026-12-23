import Uniform2754LightPooledCounts
import Uniform2754LightPassLinear

/-! UNTESTED. Commute the two retained tag sums past the last count, then combine all arrivals with identical weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightCountBill

private theorem swapLoops (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    _root_.Uniform2754.LightCost.sumTo (fun a => _root_.Uniform2754.LightCost.sumTo (f a) n) m =
      _root_.Uniform2754.LightCost.sumTo (fun b => _root_.Uniform2754.LightCost.sumTo (fun a => f a b) m) n := by
  simp only [lightSumTo_eq]
  exact sum_comm

private theorem pass_sum (D R q k x y a c : ℕ) (W : Prices) (size : k+x ≤ q)
    (m : ℕ) (T : ℕ → ℕ → ℕ → ℕ) :
    _root_.Uniform2754.LightCost.sumTo (fun z => pass D R q k x y a c (T z) W) m =
      pass D R q k x y a c (fun n e => _root_.Uniform2754.LightCost.sumTo (fun z => T z n e) m) W := by
  simpa only [one_mul] using pass_linear D R q k x y a c W size m (fun _ => 1) T

theorem pooledSum_eq (D R q k x : ℕ) (ordinary : Labels) (wild : ℕ)
    (T : _root_.Uniform2754.LightCountBill.Counts) (W : Prices) (size : k+x ≤ q) :
    pooledSum D R q k x ordinary wild T W = ticketSum D R q k x ordinary wild T W := by
  have skip (v r : ℕ) : (if v == 0 then 0 else v * r) = v * r := by
    by_cases h : v = 0 <;> simp [h]
  simp only [pooledSum, ticketSum, prefixSum, pooledDigit, skip]
  symm
  apply congrArg (fun f => _root_.Uniform2754.LightCost.sumTo f (q+1-k-x))
  funext y
  rw [swapLoops (q+1-k-x-y) (if x == 0 then 1 else 2)]
  apply congrArg (fun f => _root_.Uniform2754.LightCost.sumTo f (if x == 0 then 1 else 2))
  funext a
  rw [swapLoops (q+1-k-x-y) (if y == 0 then 1 else 2)]
  apply congrArg (fun f => _root_.Uniform2754.LightCost.sumTo f (if y == 0 then 1 else 2))
  funext c
  simp only [pass_linear D R q k x y a c W size, pass_sum D R q k x y a c W size]
  unfold pooledDigit
  simp only [skip]

#print axioms pooledSum_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
