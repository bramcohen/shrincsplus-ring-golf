import Uniform2754TransportBottomDriverOuterPhysicalOutputs
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)

namespace Expense
variable {I : Type} [Fintype I] (μ : Law I) {q : ℕ}
open Stopped

open _root_.Alias29.Shortage (Ans card_ans)
open _root_.Uniform2754.Compiler.Tape.Outer (counting counting_ev)
def fresh (r : I → Ans → I) := ∀ f : I → ℚ, μ.ev f = μ.ev fun i => umean Ans fun y => f (r i y)
theorem mass (S : Finset Ans) :
    (umean Ans fun y => if y ∈ S then (1:ℚ) else 0) = (S.card:ℚ) / Fintype.card Ans := by
  unfold umean
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
theorem fixed_average (t : Fin q) :
    fresh (counting (Fin q → Ans)) (fun w y => Function.update w t y) := by
  intro f
  rw [counting_ev,counting_ev]
  exact Fresh.refresh t f
namespace Trace
variable (v : Trace I q) (j : Fin q) (a : Fin j.val) (t : Fin q)
theorem fair_price (r : I → Ans → I) (law : fresh μ r)
    (same : ∀ i y, v.delta j a t (r i y) = v.delta j a t i)
    (cap : ∀ i, ∃ u : Target, ∀ y, v.success t (r i y) → y ∈ candidates u) :
    μ.ev (v.scored j a t) ≤ rootRate * μ.ev (v.delta j a t) := by
  rw [law (v.scored j a t),←RootGame.mul]
  apply RootGame.mono
  intro i
  obtain ⟨u,m⟩ := cap i
  have nn : 0 ≤ v.delta j a t i := by unfold delta; split <;> decide
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hit u) nn)
  rw [←mass,←umean_mul_right]
  apply umean_mono
  intro y
  unfold scored
  rw [same]
  split
  · rename_i h
    rw [if_pos (m y h),one_mul]
  · split <;> simp [nn]
#print axioms fair_price
end Trace
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
