import Uniform2754LightGroupOffset

/-! UNTESTED. The inner sum now fixes one pair of back indices.
Only the side flag can still change with the offset. -/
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

private theorem pad_offset (D a : ℕ) (ha : a ≤ D) (f : ℕ → ℕ) :
    (∑ b ∈ range (D-a+1), f b) =
      ∑ b ∈ range (D+1), if a+b ≤ D then f b else 0 := by
  refine Eq.trans ?_ (sum_subset (range_mono (by omega : D-a+1 ≤ D+1)) ?_)
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    exact (if_pos (by omega : a+b ≤ D)).symm
  · intro b _ hb
    rw [mem_range] at hb
    exact if_neg (by omega)

private theorem transpose_offset (D : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ range (D+1), ∑ x ∈ range (D-r+1), f r x) =
      ∑ x ∈ range (D+1), ∑ r ∈ range (D-x+1), f r x := by
  trans ∑ r ∈ range (D+1), ∑ x ∈ range (D+1), if r+x ≤ D then f r x else 0
  · exact sum_congr rfl fun r hr => pad_offset D r (Nat.le_of_lt_succ (mem_range.mp hr)) (f r)
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [pad_offset D x (Nat.le_of_lt_succ (mem_range.mp hx))]
  exact sum_congr rfl fun r _ => by rw [Nat.add_comm r x]

theorem contraction_triangle (q D j s : ℕ) (F G : Side) :
    contraction q D j s F G =
      ∑ x ∈ range (D+1), ∑ i ∈ range (min x j+1), ∑ r ∈ range (D-x+1),
        raiseTicket (2*q) (D+s+r) (offsetCell D j s r x i F G) := by
  rw [contraction, loopEq]
  trans ∑ r ∈ range (D+1), ∑ x ∈ range (D-r+1), ∑ i ∈ range (min x j+1),
    raiseTicket (2*q) (D+s+r) (offsetCell D j s r x i F G)
  · refine sum_congr rfl fun r hr => ?_
    rw [rawDot_offset D j s r F G (Nat.le_of_lt_succ (mem_range.mp hr))]
    simp only [raiseTicket, sum_mul]
  rw [transpose_offset]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms contraction_triangle
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
