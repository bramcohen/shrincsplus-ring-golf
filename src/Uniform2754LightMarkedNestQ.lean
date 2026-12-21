import Uniform2754LightPrefixSum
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
/-- UNTESTED.  The nested `sumTo` over the index set `k + x + y + z <= q` of `allMarked q` with one tag per
nonzero count, for every `q` (the q7 wave amount is `q = 7`). -/
def amountAt (q : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun k => _root_.Uniform2754.LightCost.sumTo (fun x =>
    _root_.Uniform2754.LightCost.sumTo (fun y => _root_.Uniform2754.LightCost.sumTo (fun z =>
      _root_.Uniform2754.LightCost.sumTo (fun a => _root_.Uniform2754.LightCost.sumTo (fun b =>
        _root_.Uniform2754.LightCost.sumTo (fun t => G k x y z a b t)
          (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
      (q+1-k-x-y)) (q+1-k-x)) (q+1-k)) (q+1)

/-- UNTESTED.  A sum over the marked states of `allMarked q` as the nested `sumTo` of the wave amount, for every
`q`. -/
theorem sum_allMarked_amountAt (q : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ s ∈ allMarked q, F s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three =
      amountAt q F := by
  unfold amountAt
  rw [sum_allMarked_nest, _root_.Uniform2754.LightCost.sumTo_eq_range]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show q-k+1 = q+1-k by omega]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_range.mp hx
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show q-k-x+1 = q+1-k-x by omega]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.mp hy
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, show q-k-x-y+1 = q+1-k-x-y by omega]
  refine sum_congr rfl fun z hz => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange x]
  refine sum_congr rfl fun a ha => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange y]
  refine sum_congr rfl fun b hb => ?_
  rw [_root_.Uniform2754.LightCost.sumTo_eq_range, tagRange z]

/-- UNTESTED.  The `q`-generic form of the summed prefix bound (checklist item 1): states of `allMarked q`
weighted by `v` below a table `m` at their field tuples give a priced sum below the wave amount of the table. -/
theorem prefix_le_amountAt (q : ℕ) (v : Marked → ℕ) (m fee : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ s ∈ allMarked q,
      v s ≤ m s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three) :
    ∑ s ∈ allMarked q, v s * fee s.base.lit s.base.one s.base.two s.base.three s.one s.two s.three ≤
      amountAt q (fun k x y z a b t =>
        if m k x y z a b t == 0 then 0 else m k x y z a b t * fee k x y z a b t) :=
  (sum_le_sum fun s hs => mul_le_guard _ _ _ (h s hs)).trans
    (le_of_eq (sum_allMarked_amountAt q fun k x y z a b t =>
      if m k x y z a b t == 0 then 0 else m k x y z a b t * fee k x y z a b t))

#print axioms sum_allMarked_amountAt
#print axioms prefix_le_amountAt
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
