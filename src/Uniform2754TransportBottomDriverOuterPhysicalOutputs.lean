import Uniform2754TransportBottomDriverOuterPhysicalPrefix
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
def leaf (x : Ans) := x.toNat % 2^119 + (x.toNat / 2^128 % 2^64 % 131)*2^119
theorem leaf_hit (y : ℕ) : ((Column.pre leaf y).card : ℚ)/Fintype.card Ans ≤ leafRate := by
  have h1 : (Column.pre leaf y).card ≤ #(range (2^9) ×ˢ (range (2^64/131+1) ×ˢ range (2^64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat/2^119%2^9,v.toNat/2^128%2^64/131,v.toNat/2^192))
      (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
      omega
    · have eq := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      simp only [Prod.mk.injEq,leaf] at e eq
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product,card_product,card_range,card_range,card_range] at h1
  rw [card_ans]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)).trans (by unfold leafRate; decide +kernel)

inductive Target where
  | root (v : Column.Root)
  | bottom (y : ℕ)
  | none
def candidates : Target → Finset Ans
  | .root v => Column.pre Column.reduce v
  | .bottom y => Column.pre leaf y
  | .none => ∅
theorem hit (u : Target) : ((candidates u).card:ℚ) / Fintype.card Ans ≤ rootRate := by
  cases u with
  | root v => exact rootPrice v
  | bottom y => exact (leaf_hit y).trans rates.1
  | none => simpa [candidates] using rates.2.1
#print axioms hit
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
