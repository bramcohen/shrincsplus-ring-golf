import Uniform2754LightCellCheck
import Uniform2754LightDotSlices

/-! UNTESTED. Check packed witnesses only on the arrival triangle.
A zero arrival skips the cell checks. The final dot uses the same
witness function as the per-row checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later WideFinal
noncomputable section
set_option maxHeartbeats 2800000

def checkWitnessWindow (i : Fin 3) (q : ℕ) (w : Window) (limit : ℕ)
    (wit : ℕ → RowWitness) (B : ℕ → CellBounds) : Bool :=
  let n := q-w.k-w.x
  ((List.range (n+1)).all fun e =>
    (List.range (n-e+1)).all fun l =>
      let x := e+(q+1)*l
      if digitArrival i q w x = 0 then true else
        let r := wit x
        decide (r.M = n-e-l) && coldCheck r.M r.b r.A r.C r.X r.Y && checkCells r (B x)) &&
  decide (2^144 * tableLoop i q w (witnessTable q w wit) ≤
    limit * vDen gridUnit q w n 0)

def ValidWindowBounds (F : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window)
    (wit : ℕ → RowWitness) (B : ℕ → CellBounds) : Prop :=
  ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
    (B x).Valid F i q inc fst w x (wit x).M

theorem digitRows_of_checkedWindow {i : Fin 3} {q : ℕ} {inc fst : Bool} {w : Window}
    {limit : ℕ} {F : FeeTable} {wit : ℕ → RowWitness} {B : ℕ → CellBounds}
    (hq : q ≤ 28) (fees : FeeTableBound gridUnit q inc F)
    (valid : ValidWindowBounds F i q inc fst w wit B)
    (ok : checkWitnessWindow i q w limit wit B = true) :
    DigitRows i q inc fst w limit := by
  simp only [checkWitnessWindow, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at ok
  obtain ⟨rows, total⟩ := ok
  refine digitRows_of_table i q inc fst w limit (witnessTable q w wit) ?_ ?_
  · refine tableBound_of_witnesses i q inc fst w hq F fees wit ?_
    intro x hx act nz
    have h := rows (x%(q+1)) (by omega) (x/(q+1)) (by omega)
    rw [Nat.mod_add_div, if_neg nz] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨size, carry⟩, cells⟩ := h
    refine ⟨carry, ?_, rowCells_of_check (valid x hx act nz) cells⟩
    change (wit x).M = q-(w.k+x%(q+1)+x/(q+1))-w.x
    omega
  · rwa [tableLoop_eq] at total

#print axioms digitRows_of_checkedWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
