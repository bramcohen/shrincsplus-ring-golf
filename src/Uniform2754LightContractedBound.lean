import Uniform2754LightContractedGroup
/-!
UNTESTED (not built by the author).

The per-`r` row bound of the b7 source, generic in the upper table: if `cached * F <= U` entrywise, then
`(sum over d of contracted) * F` is at most the sum over `r < 5` of the sums, over `d`, `s` and the selected masks
with `(due inc d m).card = r`, of `weight * U`.  With `F = feeDen q` and `U = cachedUpper`, each `r`-term is exactly
w2's `V_r`.  No `sorry`.
-/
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

open PhysicalSum.ChainRim
namespace WideFinal

theorem contracted_le_rows (C R : ℕ) (i : Fin 3) (n : ℕ) (inc fst : Bool) (w : Window) (E L F : ℕ)
    (U : Fin 4 → ℕ → Mask → ℕ → ℕ)
    (hU : ∀ d s m r, cached R n d (advance w E L) s m r * F ≤ U d s m r) :
    (∑ d : Fin 4, contracted C R i n d inc fst w E L) * F ≤
      ∑ r ∈ range 5, ∑ d : Fin 4,
        ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
          ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r,
            weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
              (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m * U d s m r := by
  rw [sum_mul]
  have step : ∀ d : Fin 4, contracted C R i n d inc fst w E L * F ≤
      ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
        ∑ r ∈ range 5,
          ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r,
            weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
              (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m * U d s m r := by
    intro d
    rw [contracted_by_card, sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun m _ => ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hU d s m r)
  calc ∑ d : Fin 4, contracted C R i n d inc fst w E L * F
      ≤ ∑ d : Fin 4,
        ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
          ∑ r ∈ range 5,
            ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r,
              weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
              (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m * U d s m r :=
        sum_le_sum fun d _ => step d
    _ = ∑ d : Fin 4, ∑ r ∈ range 5,
        ∑ s ∈ range (populationSize w.k (fun t : Bool => if t then L else E) + 1),
          ∑ m ∈ Paired.Duty.selected d inc fst with (Partial.due inc d m).card = r,
            weight C (Event.width i) w.k (fun t : Bool => if t then L else E) n
              (n - (advance w E L).k) (E+L) s (Partial.due inc d m) m * U d s m r :=
        sum_congr rfl fun d _ => sum_comm
    _ = _ := sum_comm

#print axioms contracted_le_rows
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
