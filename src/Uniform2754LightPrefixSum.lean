import Uniform2754LightMarkedNest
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
/-- UNTESTED.  The nested `sumTo` over the q7 index set `k + x + y + z <= 7` with one tag per nonzero count
(the shape of the q7 wave amount): the sum of `G k x y z a b t` over it. -/
def amountSeven (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun k => _root_.Uniform2754.LightCost.sumTo (fun x =>
    _root_.Uniform2754.LightCost.sumTo (fun y => _root_.Uniform2754.LightCost.sumTo (fun z =>
      _root_.Uniform2754.LightCost.sumTo (fun a => _root_.Uniform2754.LightCost.sumTo (fun b =>
        _root_.Uniform2754.LightCost.sumTo (fun t => G k x y z a b t)
          (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
      (8-k-x-y)) (8-k-x)) (8-k)) 8

/-- UNTESTED.  A weight dominated by a table value is dominated after pricing, with the zero guard of the wave
amount. -/
theorem mul_le_guard (v m f : ℕ) (h : v ≤ m) : v * f ≤ if m == 0 then 0 else m * f := by
  by_cases h0 : m = 0
  · have hv : v = 0 := by omega
    subst hv
    simp
  · simp only [beq_iff_eq, h0, if_false]
    exact Nat.mul_le_mul_right _ h

/-- UNTESTED.  Item 1 of the q7 checklist, summed: if every marked state of `allMarked 7` has weight `v s` at most
the table value `m` at its field tuple, then the priced sum of the weights is at most the wave amount of the table with
the same fees. -/
theorem prefix_le_amount (v : Marked → ℕ) (m fee : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ s ∈ allMarked 7,
      v s ≤ m s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three) :
    ∑ s ∈ allMarked 7, v s * fee s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three ≤
      amountSeven (fun k x y z a b t => if m k x y z a b t == 0 then 0 else m k x y z a b t * fee k x y z a b t) :=
  (sum_le_sum fun s hs => mul_le_guard _ _ _ (h s hs)).trans
    (le_of_eq (sum_allMarked_seven fun k x y z a b t =>
      if m k x y z a b t == 0 then 0 else m k x y z a b t * fee k x y z a b t))

#print axioms mul_le_guard
#print axioms prefix_le_amount
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
