import Uniform2754LightGroupLift

/-! UNTESTED. Subtracting the same offset from the two front
indices makes both back coordinates independent of that offset. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

private theorem skip_prefix (f : ℕ → ℕ) (r n : ℕ) (hr : r ≤ n)
    (z : ∀ a < r, f a = 0) :
    (∑ a ∈ range (n+1), f a) = ∑ x ∈ range (n-r+1), f (r+x) := by
  have prefix : ∑ a ∈ range r, f a = 0 :=
    sum_eq_zero fun a ha => z a (mem_range.mp ha)
  rw [show n+1=r+(n-r+1) by omega, sum_range_add, prefix, zero_add]

def offsetCell (D j s r x i : ℕ) (F G : Side) :=
  if j-i ≤ D-x+s then rawEntry s r (r+x) (r+i) (D-x+s) (j-i) F G else 0

theorem rawDot_offset (D j s r : ℕ) (F G : Side) (hr : r ≤ D) :
    rawDot D j s r F G =
      ∑ x ∈ range (D-r+1), ∑ i ∈ range (min x j+1), offsetCell D j s r x i F G := by
  simp only [rawDot, loopEq]
  rw [skip_prefix _ r D hr]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    have lo : r ≤ min (r+x) (r+j) := by omega
    rw [skip_prefix _ r _ lo]
    · rw [show min (r+x) (r+j)-r = min x j by omega]
      refine sum_congr rfl fun i _ => ?_
      simp only [offsetCell, show D-(r+x)+s+r = D-x+s by omega,
        show r+i-r=i by omega, show r ≤ r+i by omega, true_and]
    · intro h hh
      exact if_neg (by omega)
  · intro a ha
    refine sum_eq_zero fun h hh => ?_
    rw [mem_range] at hh
    exact if_neg (by omega)

#print axioms rawDot_offset
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
