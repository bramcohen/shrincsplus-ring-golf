import Uniform2754LightSlotGridDot
import Uniform2754LightCostSwap

/-! UNTESTED. Account for arrivals above the packed cutoff separately.
Each of the eight omitted rows uses its own bound on the contracted weight,
including the normalization powers and the occupancy check. -/
namespace Uniform2754.LightSlotTail
open Finset Uniform2754.LightCost Uniform2754.LightSlotGrid
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord incomingWord_expansion)
set_option maxHeartbeats 1400000

def weight (D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n e : ℕ) :=
  if w.k+w.x+n ≤ 16 then
    D^(16-n) * R^(16-(w.k+n)) * eWeight w.k n W (F n) e
  else 0

def bill (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) :=
  costN D R 16 w.k w.x n (incomingWord u b 16 w) W (F n)

theorem bill_eq (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hc : slotCount (groups w u b 16) ≤ 16)
    (n : ℕ) (hn : n ≤ 16) :
    bill u b D R w W F n =
      ∑ e ∈ range (n+1), table (rates (groups w u b 16)) n e * weight D R w W F n e := by
  rw [bill, costN_by_e, sumTo_eq_range]
  by_cases h : w.k+w.x+n ≤ 16
  · rw [if_pos h, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [weight, if_pos h, table_entry 16 _ hc n hn e (Nat.le_of_lt_succ (mem_range.mp he)),
      entry, incomingWord_expansion, mul_left_comm]
  · simp [h, weight]

def spill (xs : Rates) (cap : ℕ → ℕ) :=
  ∑ j ∈ range 8, rowMass xs (9+j) * cap (9+j)

theorem full_le (u b D R : ℕ) (w : Window) (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hc : slotCount (groups w u b 16) ≤ 16)
    (cap : ℕ → ℕ)
    (hcap : ∀ n, 9 ≤ n → n ≤ 16 → ∀ e ≤ n, weight D R w W F n e ≤ cap n) :
    (∑ n ∈ range 17, bill u b D R w W F n) ≤
      (∑ n ∈ range 9, bill u b D R w W F n) + spill (rates (groups w u b 16)) cap := by
  rw [show (17:ℕ) = 9+8 from rfl, sum_range_add, spill]
  refine Nat.add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  have hj' := mem_range.mp hj
  rw [bill_eq u b D R w W F hc (9+j) (by omega), rowMass, sum_mul]
  exact sum_le_sum fun e he => Nat.mul_le_mul_left _
    (hcap (9+j) (by omega) (by omega) e (Nat.le_of_lt_succ (mem_range.mp he)))

#print axioms bill_eq
#print axioms full_le
end Uniform2754.LightSlotTail
