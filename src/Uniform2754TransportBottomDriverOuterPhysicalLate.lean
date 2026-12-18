import Uniform2754TransportBottomDriverOuterPhysicalResample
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
variable (cost x : I → ℚ)
theorem by_set (r : I → Ans → I) (law : fresh μ r) (cover : ∀ i, ∃ S : Finset Ans,
    (S.card:ℚ) ≤ x i ∧ ∀ y, cost (r i y) ≤ if y ∈ S then 1 else 0) :
    μ.ev cost ≤ μ.ev x * atom := by
  rw [law cost,mul_comm,←RootGame.mul]
  apply RootGame.mono
  intro i
  obtain ⟨S,cap,h⟩ := cover i
  refine (umean_mono h).trans ?_
  rw [mass,card_ans,atom,div_eq_mul_one_div,mul_comm (S.card:ℚ)]
  exact mul_le_mul_of_nonneg_left cap (by positivity)
namespace Trace
variable (v : Trace I q) (j : Fin q)
theorem stage (g : Fin 7 → I → ℚ) (m : I → ℚ)
    (covers : ∀ i, v.cost j i ≤ (∑ l, g l i) + m i)
    (fixed : ∀ l, μ.ev (g l) ≤ atom)
    (prior : μ.ev m ≤ μ.ev (v.count j)*atom) :
    μ.ev (v.cost j) ≤ (7 + μ.ev (v.count j))*atom := by
  refine (RootGame.mono μ covers).trans ?_
  rw [RootGame.add,evsum μ g,add_mul]
  apply add_le_add _ prior
  refine (sum_le_sum (fun l _ => fixed l)).trans_eq ?_
  simp [nsmul_eq_mul]
#print axioms stage
end Trace
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
