import Uniform2752LightNumericThree
import Uniform2752LightLoadReceipts
import Uniform2752LightTerminalAt
/-! UNTESTED (never built; no toolchain). Self-contained allowance-parametric copy of the 2,753 module `Uniform2754LightNumericBudget` (not imported): the allowance
`117578906000` is the argument `A`; proofs and allowance-free defs are copied from it. Original note: UNTESTED. Only the active load indices must match. The numeric comparison then proves the original budget test without a separate vector of allowances. -/
set_option autoImplicit false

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


open _root_.Uniform2754.LightNumericBill (budgetAt rows)
open _root_.Uniform2754.LightRowPlan (cap)

theorem numeric_budget_at (allow : ℕ) {P : RootPack} (ok : P.Valid)
    (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData)
    (A : ℕ → BillInputs) (first : A 3 = threeBill p tags hits)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      A (t.val+1) = tileBill t ((data t).load t (base t)) (data t).hits (data t).bounds) :
    _root_.Uniform2754.LightNumericBill.budgetAt (A := allow) P A = loadPlanCheckAt (A := allow) (tileBudget p tags hits base data) := by
  have atThree : _root_.Uniform2754.LightRowPlan.cap 3 (_root_.Uniform2754.LightNumericBill.rows P 3 (A 3)) = tileBudget p tags hits base data 3 := by
    rw [first, numeric_three, ← packedBudget_eq ok] <;> rfl
  have atLater (t : Fin 28) (lo : 3 ≤ t.val) :
      _root_.Uniform2754.LightRowPlan.cap (t.val+1) (_root_.Uniform2754.LightNumericBill.rows P (t.val+1) (A (t.val+1))) = tileBudget p tags hits base data (t.val+1) := by
    rw [later t lo, numeric_tile, ← packedBudget_eq ok, packedBudget,
      if_neg (show t.val+1 ≠ 3 by omega), dif_pos (show 4 ≤ t.val+1 ∧ t.val+1 ≤ 28 by omega)]
  have part : _root_.Uniform2754.LightCost.sumTo
      (fun j => _root_.Uniform2754.LightRowPlan.cap (3+j+1) (_root_.Uniform2754.LightNumericBill.rows P (3+j+1) (A (3+j+1)))) 25 =
      _root_.Uniform2754.LightCost.sumTo (fun j => tileBudget p tags hits base data (3+j+1)) 25 := by
    rw [lightSumTo_eq, lightSumTo_eq]
    refine sum_congr rfl fun j hj => ?_
    have bound := mem_range.mp hj
    exact atLater ⟨3+j, by omega⟩ (by change 3 ≤ 3+j; omega)
  unfold _root_.Uniform2754.LightNumericBill.budgetAt _root_.Uniform2754.LightRowPlan.checkAt loadPlanCheckAt
  rw [atThree, part]

#print axioms numeric_budget_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

