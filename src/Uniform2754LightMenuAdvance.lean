import Uniform2754LightMenuChain
import Uniform2754LightCostBridge

/-! UNTESTED. Each stage takes an already evaluated menu. The sum
uses numeric loops up to the remaining capacity of this window. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

namespace FitMenu

def stageCost (u b q : ℕ) (p : Menu) (h : Bool) (w : Window) :=
  _root_.Uniform2754.LightCost.sumTo (fun n =>
    costN (den u b) (16*radix b) q w.k w.x n (incomingWord u b q w)
      (fun e l s hb t => slicedWord 5 u b w.k e l s h true (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit))) (q-w.k-w.x+1)

theorem stageCost_eq (u b q : ℕ) (p : Menu) (h : Bool) (w : Window) :
    stageCost u b q p h w = ∑ n ∈ range (q+1), cost u b q p h w n := by
  rw [stageCost, lightSumTo_eq]
  trans ∑ n ∈ range (q-w.k-w.x+1), cost u b q p h w n
  · refine sum_congr rfl fun n _ => ?_
    exact (slicedCost_eq_costN 5 u b q w h true (incomingWord u b q w) (P q p) n).symm
  · refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
    rw [mem_range] at hn
    rw [cost, slicedCost, if_neg (show ¬ w.k+w.x+n ≤ q by omega)]

def advanceMenu (u b q : ℕ) (base p : Menu) :=
  fit q (1000 * advanceUnit u b q 1) base (fun h w => 999 * stageCost u b q p h w)

theorem advanceMenu_eq (u q m : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ) :
    advanceMenu u (7-(m+1)) q (base (m+1)) (chain u q base L m) =
      chain u q base L (m+1) := by
  conv_rhs => rw [chain]
  simp only [advanceMenu, stageCost_eq]

#print axioms advanceMenu_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
