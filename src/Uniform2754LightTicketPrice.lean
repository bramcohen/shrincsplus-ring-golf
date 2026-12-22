import Uniform2754LightTicketPrefix
import Uniform2754LightCostBridge

/-! UNTESTED. Evaluate first transitions without scanning the 24 menu
cells for each outgoing slot. The continuation lookup selects its own
group and hit. Rows beyond the available capacity vanish. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2400000

def ticketPrice (u b q : ℕ) (p : Menu) (w : Window) :=
  sumTo (fun n =>
    costN (den u b) (16*radix b) q w.k w.x n (incomingWord u b q w)
      (fun e l s hb t => slicedWord 5 u b w.k e l s false false (decide (hb = 1))
        ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
      (fun hb s hit => P q p (decide (hb = 1)) true
        (Paired.Duty.fullStep w q (w.k+n) s hit))) (q-w.k-w.x+1)

theorem ticketPrice_eq (u b q : ℕ) (p : Menu) (w : Window) :
    ticketPrice u b q p w = recordPrice u b q p w := by
  rw [ticketPrice, lightSumTo_eq, recordPrice_eq, slicedPass]
  trans ∑ n ∈ range (q-w.k-w.x+1),
    slicedCost 5 u b q w false false (incomingWord u b q w) (P q p) n
  · refine sum_congr rfl fun n _ => ?_
    exact (slicedCost_eq_costN 5 u b q w false false (incomingWord u b q w) (P q p) n).symm
  · refine sum_subset (range_mono (by omega)) fun n _ hn => ?_
    rw [mem_range] at hn
    rw [slicedCost, if_neg (show ¬ w.k+w.x+n ≤ q by omega)]

def ticketRoot (u q : ℕ) (p : Menu) :=
  sumTo (fun l => q.choose l * ((u-1)^(q-l) *
    ticketPrice u 0 q p (Paired.Duty.start (Reuse.origin l)))) (q+1)

theorem ticketRoot_eq (u q : ℕ) (p : Menu) :
    ticketRoot u q p = rootNumerator u q p := by
  simp only [ticketRoot, lightSumTo_eq, ticketPrice_eq, rootNumerator]

#print axioms ticketPrice_eq
#print axioms ticketRoot_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
