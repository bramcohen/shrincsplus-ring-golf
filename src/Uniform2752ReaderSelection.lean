import Uniform2752ReaderDecodedRows
import Uniform2754TransportBottomDriverOuterFib
import Uniform2754TransportBottomDriverFair

/-! Marginalize the selector in the prepared tag sum. The source reader
may depend on the selector itself. A physical statistic depending only on
the combined rows and their decoded table has a uniform rows presentation. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] tab frame msg
variable {B E : Type} [Fintype B] [Fintype E] {q : ℕ}
    (base : B → E) (selector : B → FibTab) (w : B → ℝ≥0∞)
    (p : E → ℝ≥0∞) (decoder : E → BitVec 256 → Option Answer)

/-- The finite selector check is made for each base and selector atom.
Several different leaves can induce the same pair. -/
def SelectorMass : Prop :=
  ∀ e f, ∑ b ∈ univ.filter (fun b => (base b, selector b) = (e,f)), w b =
    p e * Pr[= f | SF (decoder e)]

variable (h : SelectorMass base selector w p decoder)
include h

theorem selector_ev (F : E → FibTab → ℝ≥0∞) :
    (∑ b, w b * F (base b) (selector b)) =
    ∑ e, p e * expectedValue (SF (decoder e)) (F e) := by
  rw [← sum_fiberwise (s := univ) (g := fun b => (base b, selector b)), Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [expectedValue_def, tsum_fintype, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_assoc, ← h e f, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have he := (mem_filter.mp hb).2
  rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]

theorem selected_rows (starts : E → ProbComp Starts)
    (G : E → Starts → Rows → DigTab → Tape q → ℝ≥0∞) :
    (∑ b, w b * expectedValue (starts (base b)) (fun r =>
      expectedValue (ST (decoder (base b))) (fun H =>
        avg (fair q) (G (base b) r (combined (selector b) H) H)))) =
    ∑ e, p e * expectedValue (starts e) (fun r =>
      expectedValue (Counter92.uniform Rows) (fun rows =>
        avg (fair q) (G e r rows (rawH (decoder e) rows)))) := by
  rw [selector_ev base selector w p decoder h (fun e f =>
    expectedValue (starts e) (fun r => expectedValue (ST (decoder e)) (fun H =>
      avg (fair q) (G e r (combined f H) H))))]
  refine sum_congr rfl fun e _ => ?_
  rw [swap_draw _ _ (fun f r => expectedValue (ST (decoder e)) (fun H =>
    avg (fair q) (G e r (combined f H) H)))]
  exact congrArg (fun x => p e * x) (congrArg (expectedValue (starts e))
    (funext fun r => decoded_rows (decoder e) (fun rows H => avg (fair q) (G e r rows H))))

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
