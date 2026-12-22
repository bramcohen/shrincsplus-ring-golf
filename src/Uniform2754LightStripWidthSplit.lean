import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Uniform2754LightFitsRow

/-! UNTESTED. The three widths of a row obligation are separated by `Fin 3` case elimination, so each width can bring its own independently
proved certificate. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan

/-- UNTESTED. A statement for every width from the three widths separately. -/
theorem forall_width (R : Fin 3 → Prop) (h0 : R 0) (h1 : R 1) (h2 : R 2) : ∀ i, R i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- UNTESTED. The row certificates of all three widths at a stage from one certificate per width. -/
theorem fitsRow_widths (P : Packed) (q : Nat) (v : Payload) (b : Nat) (c : Fin 3 → Nat)
    (h0 : fitsRow P q v b 0 (c 0) = true) (h1 : fitsRow P q v b 1 (c 1) = true)
    (h2 : fitsRow P q v b 2 (c 2) = true) : ∀ i, fitsRow P q v b i (c i) = true :=
  forall_width (fun i => fitsRow P q v b i (c i) = true) h0 h1 h2

#print axioms forall_width
#print axioms fitsRow_widths
end Uniform2754.LightNumericBill
