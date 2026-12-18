import Uniform2754TransportBottomDriverOuterPhysicalStage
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
def endpoint (x : Ans) := x.toNat % 2^121 + (x.toNat / 2^128 % 2^64 % 131)*2^121
theorem end_hit (y : ℕ) : ((Column.pre endpoint y).card : ℚ)/Fintype.card Ans ≤ (1/2^128:ℚ) := by
  have h1 : (Column.pre endpoint y).card ≤ #(range (2^7) ×ˢ (range (2^64/131+1) ×ˢ range (2^64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat/2^121%2^7,v.toNat/2^128%2^64/131,v.toNat/2^192))
      (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
      omega
    · have eq := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
      simp only [Prod.mk.injEq,endpoint] at e eq
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product,card_product,card_range,card_range,card_range] at h1
  rw [card_ans]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)).trans (by decide +kernel)


theorem pair_hit (m : Ans → Ans → ℚ) (x y : ℕ) (ok : ∀ u v, m u v ≤ 1 ∧
    (0 < m u v → endpoint u = x ∧ endpoint v = y)) :
    (umean Ans fun u => umean Ans (m u)) ≤ atom := by
  let a := fun b u => if u ∈ Column.pre endpoint b then (1:ℚ) else 0
  have cap (b : ℕ) : umean Ans (a b) ≤ 1/2^128 := (mass _).trans_le (end_hit b)
  have nn (b : ℕ) : 0 ≤ umean Ans (a b) := by
    unfold a
    rw [mass]
    positivity
  calc
    _ ≤ umean Ans (fun u => umean Ans (fun v => a x u * a y v)) := by
      apply umean_mono
      intro u
      apply umean_mono
      intro v
      by_cases h : 0 < m u v
      · obtain ⟨b,c⟩ := (ok u v).2 h
        simpa [a,Column.pre,b,c] using (ok u v).1
      exact (le_of_not_gt h).trans (mul_nonneg (by unfold a; split <;> decide) (by unfold a; split <;> decide))
    _ = umean Ans (a x) * umean Ans (a y) := by simp only [umean_mul_left,umean_mul_right]
    _ ≤ (1/2^128:ℚ)*(1/2^128) := mul_le_mul (cap x) (cap y) (nn y) (by positivity)
    _ = atom := by unfold atom; decide +kernel
#print axioms pair_hit
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
