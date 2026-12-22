import Uniform2754LightLaneAgreement
import Uniform2754LightSparsePass

/-! UNTESTED. The arrival coefficient depends on the second and third
tags only. A single certificate covers all choices of the first tag,
including both incoming flags and every continuation menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

def checkArrivalTable (u b q : ℕ) (w : Window) (data : ℕ → ℕ → ℕ) :=
  (List.range (q-w.k-w.x+1)).all fun n =>
    (List.range (n+1)).all fun e => data n e == arrival u b q w n e

def tablePass (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) (data : ℕ → ℕ → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun n =>
    sparseCost (den u b) (16*radix b) q w.k w.x n (fun a => data n (a%(q+1)))
      (fun e l s hb t => slicedWord 5 u b w.k e l s i j (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit))) (q-w.k-w.x+1)

theorem tablePass_eq (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window)
    (data : ℕ → ℕ → ℕ) (ok : checkArrivalTable u b q w data = true) (x : ℕ) :
    tablePass u b q p i j { w with tx := x } data =
      sparsePass u b q p i j { w with tx := x } := by
  simp only [checkArrivalTable, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  rw [tablePass, sparsePass, lightSumTo_eq, lightSumTo_eq]
  refine sum_congr rfl fun n hn => ?_
  apply sparseCost_lanes
  intro active e he
  change w.k+w.x+n ≤ q at active
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show e < q+1 by omega)]
  exact (ok n (mem_range.mp hn) e (Nat.lt_succ_of_le he)).trans
    (arrival_eq u b q { w with tx := x } n e)

#print axioms tablePass_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
