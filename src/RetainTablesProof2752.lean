import RetainTables2752
import RetainSparseMenuProof2752
import RetainFeeBaseProof2752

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

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep
open WideFinal
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open RetainPacked2752 (Tables rearSum menuGroups limitAt)

def tables (q : ℕ) : Tables where
  front := fun d m r b => earlyBlock r q d b (LightMaskList.maskOf m)
  rear := fun r h v big a e i =>
    if r=0 then finalRows q h (LightMaskList.maskOf v) big e a i
    else finalRows4 q h (LightMaskList.maskOf v) big e a i
  rank := fun s p y j v => directRank (2^500) s (LightMaskList.maskOf v) p y j

theorem isolated_eq : ∀ m : Fin 16, isolated (LightMaskList.maskOf m.val) ↔
    m.val = 4 ∨ m.val = 8 := by
  unfold isolated
  decide +kernel

theorem late_eq (lim v : ℕ) (hv : v < 16) :
    RetainPacked2752.late lim v = lateClass (LightMaskList.maskOf v) lim := by
  have h : isolated (LightMaskList.maskOf v) ↔ v = 4 ∨ v = 8 := isolated_eq ⟨v,hv⟩
  simp only [RetainPacked2752.late, lateClass, h]

theorem rearSum_eq (q r lim s p y j : ℕ) (big : Bool) (a : ℕ) :
    rearSum (tables q) r lim s p y j big a = lateBlock r q lim big a
      (fun v => directRank (2^500) s v p y j) := by
  funext e i
  rw [rearSum, packedAdd, addRange_eq, lateBlock, LightMaskList.sum_masks]
  refine sum_congr rfl fun v hv => ?_
  rw [late_eq lim v (mem_range.mp hv)]
  <;> rfl

theorem menuGroups_eq (q : ℕ) : menuGroups q (tables q) = groups q := by
  funext d m r b s p y D j a i
  simp only [menuGroups, menu_eq, rearSum_eq]
  <;> rfl

theorem priceTables_eq (q : ℕ) :
    RetainPacked2752.priceTables q sixRows (tables q) = tariff q := by
  rw [RetainPacked2752.priceTables, menuGroups_eq, sixFee_eq]

theorem tableBudget (D : Books) (S : Thresholds) (t : Fin 28) (ht : 2 < t.val+1)
    (M : Fin 3 → ℕ) (ticks : ℕ)
    (bound : ∀ i, RetainPacked2752.scoreTables (config D i (t.val+1) (S i t).1 (S i t).2)
        sixRows (tables (t.val+1)) ≤ M i)
    (check : (∑ i, widthTotal t i (M i)) * 10^9 ≤
        ticks * (widthDen * walkUnit (t.val+1))) :
    (∑ p ∈ range 8, subtotal D S t p) ≤ (ticks : ℚ) / 10^9 := by
  refine pricedBudget D S t ht M ticks (fun i => ?_) check
  rw [← priceTables_eq]
  exact bound i

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
