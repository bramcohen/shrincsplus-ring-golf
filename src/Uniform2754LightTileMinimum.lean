import Uniform2754LightTileCap

/-! UNTESTED. An expensive load can be verified one row at a time with exactly the same attainable budget. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open FittedLoad (markedAllocation markedPrefixTotal least_of_rowOk list_sum_map_le)

theorem tileCap_le_iff (F : FittedLoad) (t : Fin 28) (lo : 3 ≤ t.val)
    (hits : Fin 3 → ℕ → ℕ) (v : PrefixBounds) (c : ℕ) :
    tileCap F t hits v ≤ c ↔
      ∃ a, (∀ i, priceTotals F t hits v a i = true) ∧ markedAllocation a c = true := by
  rw [tileCap, ← allocation_later_min (t.val+1) (by omega)]
  constructor
  · exact fun h => ⟨_, priceTotals_auto F t hits v, h⟩
  rintro ⟨a, rows, total⟩
  simp only [markedAllocation, decide_eq_true_eq] at total ⊢
  refine le_trans (list_sum_map_le _ _ _ ?_) total
  intro j hj
  have hj' := List.mem_range.mp hj
  let i : Fin 3 := ⟨j%3, Nat.mod_lt _ (by decide)⟩
  have paid := rows i
  simp only [priceTotals, Bool.and_eq_true, List.all_eq_true, List.mem_range] at paid
  change tileUnits F t hits v (j/3) i ≤ a (j/3) i
  unfold tileUnits
  apply least_of_rowOk
  cases eq : j/3 with
  | zero => exact paid.1
  | succ b =>
    simpa only [tileRatio, if_neg (Nat.succ_ne_zero b), markedPrefixTotal] using
      paid.2 b (by omega)

#print axioms tileCap_le_iff
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
