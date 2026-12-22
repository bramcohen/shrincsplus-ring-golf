import Uniform2754LightLanePass
import Uniform2754LightPooledTicket

/-! UNTESTED. Both final labels and early-arrival splits are aggregated before applying each menu. Each retained label pair can certify its own upper amount. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightCountBill
open _root_.Uniform2754.LightPriceDigits (lanePass)

def pooledLane (D R q k x : ℕ) (ordinary : Labels) (wild : ℕ) (T : _root_.Uniform2754.LightCountBill.Counts)
    (p : Menu) (K : LaneTable) (y a c : ℕ) :=
  lanePass D R q k x y a c p (pooledDigit q k x ordinary wild T y a c) (K k)

theorem pooledLane_eq (D R q k x : ℕ) (ordinary : Labels) (wild : ℕ) (T : _root_.Uniform2754.LightCountBill.Counts)
    (p : Menu) (K : LaneTable) :
    pooledSum D R q k x ordinary wild T (numericPrices q k x p K) =
      retainedSum q k x (pooledLane D R q k x ordinary wild T p K) := by
  simp only [pooledSum, retainedSum, pooledLane, lanePass_eq]

theorem pooledLane_bound (D R q k x : ℕ) (ordinary : Labels) (wild : ℕ) (T : _root_.Uniform2754.LightCountBill.Counts)
    (p : Menu) (K : LaneTable) (v : ℕ → ℕ → ℕ → ℕ)
    (rows : ∀ y < q+1-k-x, ∀ a < (if x == 0 then 1 else 2), ∀ c < (if y == 0 then 1 else 2),
      pooledLane D R q k x ordinary wild T p K y a c ≤ v y a c) :
    pooledSum D R q k x ordinary wild T (numericPrices q k x p K) ≤ retainedSum q k x v := by
  apply pooledSum_le
  intro y hy a ha c hc
  rw [lanePass_eq]
  exact rows y hy a ha c hc

#print axioms pooledLane_eq
#print axioms pooledLane_bound
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
