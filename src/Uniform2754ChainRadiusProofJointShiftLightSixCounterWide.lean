import Uniform2754ChainRadiusProofJointShiftLightSixRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


namespace Six

namespace CounterWide

/-- Use the registered fields in their certified range. Otherwise use
    the full coefficient upper bound, including for short lanes. -/
def price (u b k n e : ℕ) (i j : Bool) (s : ℕ) (h : Bool) :=
  if n ≤ 5 ∧ k+n ≤ 6 then cachedLine u b k e (n-e) i j s h
  else upperTotal u b k e (n-e) i j s h

theorem rate_le (u b k n e : ℕ) (i j : Bool) (s : ℕ) (h : Bool)
    (hb : b ≤ 7) (hk : k+n ≤ 28) (he : e ≤ n) (hs : s ≤ k+n) :
    rate u b k n e i j s h ≤ price u b k n e i j s h := by
  by_cases hn : n ≤ 5
  · by_cases hr : k+n ≤ 6
    · simp [rate, price, hn, hr]
    simp only [rate, price, if_pos hn, if_neg hr, if_neg (show ¬(n ≤ 5 ∧ k+n ≤ 6) by omega)]
    rw [←upperTotalEq28 u b k e (n-e) i j s h hb (by omega) (by omega),
      ←Fin.sum_univ_four (slicedWord 5 u b k e (n-e) s i j h)]
    refine sum_le_sum fun t _ => ?_
    simp only [slicedWord, if_pos (show e+(n-e) ≤ 5 by omega)]
    rw [gridRead u b k e (n-e) s hb (by omega) (by omega) (by omega) i j h t]
    exact modeWide u b k (Paired.lanes e (n-e)) i j h t s
      (by simp only [populationSize, Paired.lanes, Bool.false_eq_true, ↓reduceIte]; omega)
  simp [rate, price, hn]

def dotPrice (u b k n e : ℕ) (i : Bool) (F : CountFee) :=
  sumTo (fun s => price u b k n e i true s true * F true s +
    price u b k n e i true s false * F false s) (k+n+1)

def line (u b q k : ℕ) (i : Bool) (M : ℕ → ℕ) (F : CountFee) (n : ℕ) :=
  (den u b)^(q-n) * (16*radix b)^(q-(k+n)) *
    sumTo (fun e => M (lane q n e) * dotPrice u b k n e i F) (n+1)

def run (u b q : ℕ) (F : CountFee) (i : Bool) (w : Window) :=
  sumTo (line u b q w.k i (incomingWord u b q w) F) (q-w.k+1)

theorem countRun_le (u b q : ℕ) (F : CountFee) (i : Bool) (w : Window)
    (hb : b ≤ 7) (hq : q ≤ 28) :
    countRun u b q F i w ≤ run u b q F i w := by
  unfold countRun run
  rw [sumTo_eq, sumTo_eq]
  rw [←sum_subset (range_mono (show q-w.k+1 ≤ q+1 by omega))
    (f := lineCost u b q w i true (incomingWord u b q w) F) (by
      intro n _ hn
      rw [mem_range] at hn
      exact if_neg (show ¬(w.k+w.x+n ≤ q) by omega))]
  refine sum_le_sum fun n _ => ?_
  unfold lineCost line
  split
  · rename_i hn
    apply Nat.mul_le_mul_left
    rw [sumTo_eq, sumTo_eq]
    refine sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_
    rw [mem_range] at he
    unfold dot dotPrice
    rw [sumTo_eq, sumTo_eq]
    refine sum_le_sum fun s hs => ?_
    rw [mem_range] at hs
    have step (h : Bool) := Nat.mul_le_mul_right (F h s)
      (rate_le u b w.k n e i true s h hb (by omega) (by omega) (by omega))
    exact Nat.add_le_add (step true) (step false)
  exact Nat.zero_le _

#print axioms rate_le
#print axioms countRun_le
end CounterWide
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
