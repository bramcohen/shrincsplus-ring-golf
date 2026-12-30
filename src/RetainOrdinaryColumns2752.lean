import RetainOrdinaryRead2752
import RetainMergedProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Sweep
open RetainBatch2752 (Vec)
open RetainPacked2752 (columnsAt columns rowKey)
open RetainPacked2752.OrdinaryGate (Weights openings combined)
open RetainPacked2752 (regularColumns)

theorem columns_linear (q : ℕ) (v : RetainPacked2752.State) (i : Bool)
    (F : RetainPacked2752.Column → ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (M : ℕ → Vec) :
    RetainBatch2752.value F (columns q v i true (fun j => ∑ t ∈ I, w t * M t j)) =
      ∑ t ∈ I, w t * RetainBatch2752.value F (columns q v i true (M t)) := by
  simp only [columns, RetainPacked2752.concat_eq, packedAdd, addRange_eq, mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro n _
  by_cases h : v.k+v.x+n ≤ q
  · simp only [columnsAt, if_pos h, RetainPacked2752.concat_eq, packedAdd, addRange_eq,
      RetainPacked2752.column_eq, mul_sum]
    rw [sum_comm (s := I)]
    apply sum_congr rfl
    intro e _
    simp only [sum_mul, mul_assoc]
  · simp [columnsAt, h, RetainBatch2752.value]

theorem ordinary_columns (v : RetainPacked2752.State) (w : Weights) (u d q R : ℕ)
    (h : combined v w u d q 1 1 < R) (i : Bool) (F : RetainPacked2752.Column → ℕ) :
    RetainBatch2752.value F (columns q v i true
      (_root_.Alias29.Radix.unpack R (combined v w u d q R (R^(q+1))))) =
      ∑ z ∈ range (openings v q + 1), ∑ t ∈ range (if z = 0 then 1 else 4),
        w z t * RetainBatch2752.value F (regularColumns u d q (i, {v with z := z, tz := t})) := by
  have he := funext (fun r => ordinary_read v w u d q R r h)
  rw [he]
  let M := fun z t => RetainPacked2752.incoming u d q {v with z := z, tz := t}
  let T := fun z : ℕ => range (if z = 0 then 1 else 4)
  have out := columns_linear q v i F (range (openings v q + 1)) (fun _ => 1)
    (fun z j => ∑ t ∈ T z, w z t * M z t j)
  simp only [one_mul] at out
  rw [out]
  refine sum_congr rfl fun z _ => ?_
  exact columns_linear q v i F (T z) (w z) (M z)

theorem ordinary_price (v : RetainPacked2752.State) (w : Weights) (u d q R : ℕ)
    (hu : u ≤ 64) (hd : d ≤ 7) (hq : q ≤ 28) (hv : v.k + v.x + v.y ≤ q)
    (h : combined v w u d q 1 1 < R) (i : Bool) (F : RetainPacked2752.Price) :
    RetainBatch2752.value (perColumn u d q F) (columns q v i true
      (_root_.Alias29.Radix.unpack R (combined v w u d q R (R^(q+1))))) =
      ∑ z ∈ range (openings v q + 1), ∑ t ∈ range (if z = 0 then 1 else 4),
        w z t * RetainPacked2752.ordinaryPrice u d q F (i, {v with z := z, tz := t}) := by
  rw [ordinary_columns v w u d q R h]
  refine sum_congr rfl fun z hz => sum_congr rfl fun t _ => ?_
  have hz' := mem_range.mp hz
  unfold openings at hz'
  have good : RetainPacked2752.inRange q (i, {v with z := z, tz := t}) = true := by
    simp only [RetainPacked2752.inRange, decide_eq_true_eq]
    omega
  rw [← regular_value u d q F hu hd hq]
  simp only [RetainPacked2752.regularGood, RetainPacked2752.regularRest, if_pos good,
    RetainBatch2752.value, add_zero]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
