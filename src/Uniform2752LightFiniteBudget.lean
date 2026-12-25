import Uniform2752LightPooledRows
import Uniform2752LightNumericBudget
import Uniform2752LightLoadReceipts
import Uniform2752LightTerminalAt

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightFiniteBudget`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. A finite agreement for each active load transfers the numeric comparison. The supplied weights need not be reduced fractions. -/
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


open _root_.Uniform2754.LightNumericBill (Agree budgetAt rows)
open _root_.Uniform2754.LightRowPlan (cap)

theorem finite_budget_at (allow : ℕ) {P : RootPack} (ok : P.Valid)
    (p tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (base : Fin 28 → Fin 3 → ℕ → Menu) (data : Fin 28 → TileData) (A : ℕ → BillInputs)
    (first : Agree 3 (A 3) (pooledInputs 2 (FittedLoad.three p) hits
      (fun b i => (FittedLoad.storedRatio p tags hits b i).1)))
    (later : ∀ t : Fin 28, 3 ≤ t.val → Agree (t.val+1) (A (t.val+1))
      (pooledInputs t ((data t).load t (base t)) (data t).hits
        (fun b i => tileTotal (t.val+1) ((data t).bounds b i)))) :
    _root_.Uniform2754.LightNumericBill.budgetAt (A := allow) P A = loadPlanCheckAt (A := allow) (tileBudget p tags hits base data) := by
  let B : ℕ → BillInputs := fun q =>
    if h : 4 ≤ q ∧ q ≤ 28 then
      let t : Fin 28 := ⟨q-1, by omega⟩
      tileBill t ((data t).load t (base t)) (data t).hits (data t).bounds
    else threeBill p tags hits
  have start : B 3 = threeBill p tags hits := by simp [B]
  have rest (t : Fin 28) (lo : 3 ≤ t.val) :
      B (t.val+1) = tileBill t ((data t).load t (base t)) (data t).hits (data t).bounds := by
    simp only [B, dif_pos (show 4 ≤ t.val+1 ∧ t.val+1 ≤ 28 by omega)] <;> rfl
  have eq3 : _root_.Uniform2754.LightRowPlan.cap 3 (_root_.Uniform2754.LightNumericBill.rows P 3 (A 3)) = _root_.Uniform2754.LightRowPlan.cap 3 (_root_.Uniform2754.LightNumericBill.rows P 3 (B 3)) := by
    rw [start]
    exact pooledCap_eq P 2 (FittedLoad.three p) hits
      (fun b i => (FittedLoad.storedRatio p tags hits b i).1) (A 3) first
  have eq (t : Fin 28) (lo : 3 ≤ t.val) :
      _root_.Uniform2754.LightRowPlan.cap (t.val+1) (_root_.Uniform2754.LightNumericBill.rows P (t.val+1) (A (t.val+1))) =
        _root_.Uniform2754.LightRowPlan.cap (t.val+1) (_root_.Uniform2754.LightNumericBill.rows P (t.val+1) (B (t.val+1))) := by
    rw [rest t lo]
    exact pooledCap_eq P t ((data t).load t (base t)) (data t).hits
      (fun b i => tileTotal (t.val+1) ((data t).bounds b i)) _ (later t lo)
  let tail (X : ℕ → BillInputs) := _root_.Uniform2754.LightCost.sumTo
    (fun j => _root_.Uniform2754.LightRowPlan.cap (3+j+1) (_root_.Uniform2754.LightNumericBill.rows P (3+j+1) (X (3+j+1)))) 25
  have same : tail A = tail B := by
    unfold tail
    rw [lightSumTo_eq, lightSumTo_eq]
    refine sum_congr rfl fun j hj => ?_
    have bound := mem_range.mp hj
    exact eq ⟨3+j, by omega⟩ (by change 3 ≤ 3+j; omega)
  rw [← numeric_budget_at (allow := allow) ok p tags hits base data B start rest]
  unfold _root_.Uniform2754.LightNumericBill.budgetAt _root_.Uniform2754.LightRowPlan.checkAt
  unfold tail at same
  rw [eq3, same]

#print axioms finite_budget_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

