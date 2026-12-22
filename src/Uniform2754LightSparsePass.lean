import Uniform2754LightSparseTransition
import Uniform2754LightMenuAdvance
import Uniform2754LightTicketPrice

/-! UNTESTED. Use identical numeric loops for a new ticket and a
continuation. Only the two input flags differ. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

def sparsePass (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window) :=
  _root_.Uniform2754.LightCost.sumTo (fun n =>
    sparseCost (den u b) (16*radix b) q w.k w.x n (incomingWord u b q w)
      (fun e l s hb t => slicedWord 5 u b w.k e l s i j (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit))) (q-w.k-w.x+1)

theorem sparsePass_stage (u b q : ℕ) (p : Menu) (i : Bool) :
    sparsePass u b q p i true = stageCost u b q p i := by
  funext w
  simp only [sparsePass, sparseCost_eq, stageCost]

theorem sparsePass_ticket (u b q : ℕ) (p : Menu) :
    sparsePass u b q p false false = ticketPrice u b q p := by
  funext w
  simp only [sparsePass, sparseCost_eq, ticketPrice]

#print axioms sparsePass_stage
#print axioms sparsePass_ticket
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
