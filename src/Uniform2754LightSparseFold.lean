import Uniform2754LightSparsePass
import Uniform2754LightBillFold
import Uniform2754LightCostSwap
import Uniform2754LightCostBridge

/-! UNTESTED. `sparsePass` as one Horner recurrence: `foldedSparse` replaces the weighted powers of `D` and `R`
by `LightBillFold.bill` over the per-count inner sum (through `sparseCost_eq` and `costN_by_e`), so that
`threeInnerRow` and `rootSparseQ` can use the division-free fold. Outside the physical range the pass is `0`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def foldedSparse (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) :=
  let f := fun n => _root_.Uniform2754.LightCost.sumTo (fun e => incomingWord u b q w (e + (q+1)*(n-e)) *
    eWeight w.k n
      (fun e l s hb t => slicedWord 5 u b w.k e l s i j (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit)) e) (n+1)
  if w.k+w.x ≤ q then
    _root_.Uniform2754.LightBillFold.bill (den u b) (16*radix b) q w.k w.x f
  else 0

theorem foldedSparse_eq (u b q : ℕ) (p : Menu) (i j : Bool) :
    foldedSparse u b q p i j = sparsePass u b q p i j := by
  funext w
  by_cases size : w.k+w.x ≤ q
  · unfold foldedSparse sparsePass
    rw [if_pos size, _root_.Uniform2754.LightBillFold.bill_eq _ _ _ _ _ _ size, lightSumTo_eq,
      lightSumTo_eq]
    refine sum_congr rfl fun n hn => ?_
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [sparseCost_eq, costN_by_e, if_pos (by omega)]
  · have zero : q-w.k-w.x = 0 := by omega
    simp only [foldedSparse, if_neg size, sparsePass, zero, _root_.Uniform2754.LightCost.sumTo, sparseCost, Nat.zero_add,
      Nat.add_zero]

#print axioms foldedSparse_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
