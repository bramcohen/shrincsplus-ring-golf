import RetainColumns2752
import RetainRenderProof2752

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
open RetainBatch2752 (Vec value cell)
open RetainPacked2752 (columnsAt columns rowKey)

def perColumn (u b q : ℕ) (F : RetainPacked2752.Price) :=
  cell (vectorPrice u b q F) (fun a => a.n+1)

theorem perColumn_eq (u b q : ℕ) (F : RetainPacked2752.Price)
    (w : Window) (i j : Bool) (n e : ℕ) (hn : w.k+w.x+n ≤ q) (he : e < n+1) :
    perColumn u b q F (rowKey q (packedState w) i j n,e) =
      groupPrice u b q (unpackPrice F) (groupAt q w i j n e) := by
  let a := rowKey q (packedState w) i j n
  have h : a.k+a.x+a.n ≤ q := hn
  have h' : e < a.n+1 := he
  change cell (vectorPrice u b q F) (fun z => z.n+1) (a,e) = _
  simp only [cell, if_pos h', vectorPrice, if_pos h]
  exact congrArg (groupPrice u b q (unpackPrice F)) (normalizeKey q w i j n e)

theorem columnsAt_eq (u b q : ℕ) (F : RetainPacked2752.Price)
    (w : Window) (i j : Bool) (M : Vec) (n : ℕ) (hb : b ≤ 7)
    (hq : q ≤ 28) (hm : ∀ r, M r ≤ 2^590) :
    RetainBatch2752.value (perColumn u b q F) (columnsAt q (packedState w) i j M n) =
      RetainPacked2752.cost 5 u b q (packedState w) i j M F n := by
  rw [packedCost, evalCost_eq, groupCost _ _ _ _ _ _ _ _ _ hb hq hm]
  by_cases hn : w.k+w.x+n ≤ q
  · have hw : (packedState w).k+(packedState w).x+n ≤ q := hn
    rw [columnsAt, if_pos hw, if_pos hn, RetainPacked2752.concat_eq, packedAdd, addRange_eq]
    refine sum_congr rfl fun e he => ?_
    rw [RetainPacked2752.column_eq, perColumn_eq _ _ _ _ _ _ _ _ _ hn (mem_range.mp he)]
    <;> rfl
  · have hw : ¬ (packedState w).k+(packedState w).x+n ≤ q := hn
    rw [columnsAt, if_neg hw, if_neg hn]
    rfl

theorem columns_eq (u b q : ℕ) (F : RetainPacked2752.Price)
    (x : RetainPacked2752.State) (i j : Bool) (M : Vec) (hb : b ≤ 7)
    (hq : q ≤ 28) (hm : ∀ r, M r ≤ 2^590) :
    RetainBatch2752.value (perColumn u b q F) (columns q x i j M) =
      RetainPacked2752.add (RetainPacked2752.cost 5 u b q x i j M F) (q+1) := by
  rw [columns, RetainPacked2752.concat_eq]
  refine congrArg (fun f => RetainPacked2752.add f (q+1)) ?_
  funext n
  exact columnsAt_eq u b q F (restore x) i j M n hb hq hm

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
