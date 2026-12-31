import Uniform2752TerminalRow

/-! Construct the Terminal row directly from arrival and thinning rates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
namespace Reuse
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric _root_.AgeWords Paired.RapidRank
namespace Later.Six

set_option autoImplicit false
set_option maxHeartbeats 950000

def exitRate (u b k n e : ℕ) (i j : Bool) (t : Bool × ℕ) :=
  if t.2 ≤ k+n then rate u b k n e i j t.2 t.1 else 0

theorem dot_unit (u b k n e : ℕ) (i j : Bool) (t : Bool × ℕ) :
    dot u b k n e i j (unitFee t) = exitRate u b k n e i j t := by
  rcases t with ⟨a,r⟩
  unfold dot
  rw [sumTo_eq]
  trans ∑ s ∈ range (k+n+1), if s = r then rate u b k n e i j r a else 0
  · refine sum_congr rfl fun s _ => ?_
    by_cases hs : s = r
    · subst s
      cases a <;> simp [unitFee]
    · simp [unitFee, hs]
  · simp [exitRate, Nat.lt_succ_iff]

def rateRow (u b q : ℕ) (h : Bool) (w : Window) (t : Bool × ℕ) :=
  ∑ n ∈ range (q+1),
    if w.k+w.x+n ≤ q then
      (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
        ∑ e ∈ range (n+1),
          incomingWord u b q w (lane q n e) * exitRate u b w.k n e h true t
    else 0

theorem rateRow_eq (u b q : ℕ) (h : Bool) (w : Window) (t : Bool × ℕ) :
    terminalRow u b q h w t = rateRow u b q h w t := by
  simp only [terminalRow, countRun, lineCost, sumTo_eq, dot_unit, rateRow]

theorem countRun_rateRow (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window) :
    countRun u b q F h w =
      ∑ t ∈ exits q, rateRow u b q h w t * F t.1 t.2 := by
  rw [terminalRow_eq]
  simp only [rateRow_eq]

#print axioms dot_unit
#print axioms rateRow_eq
#print axioms countRun_rateRow

end Later.Six
end Reuse
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
