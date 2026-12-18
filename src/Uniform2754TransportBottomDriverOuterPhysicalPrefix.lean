import Uniform2754TransportBottomDriverOuterPhysicalExpense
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

structure Trace (I : Type) (q : ℕ) where
  owner : Fin q → I → Option (Fin q)
  success : Fin q → I → Prop
  cost : Fin q → I → ℚ
namespace Trace
variable (v : Trace I q) (j : Fin q) (a : Fin j.val) (t : Fin q)
def delta (i : I) : ℚ :=
  if v.owner ⟨a.val,a.isLt.trans j.isLt⟩ i = some t ∧ t < j then 1 else 0
def scored (i : I) : ℚ := if v.success t i then v.delta j a t i else 0
def count (i : I) := ∑ a : Fin j.val, ∑ t, v.scored j a t i
theorem unique (i : I) : (∑ t, v.delta j a t i) ≤ 1 := by
  unfold delta
  cases h : v.owner ⟨a.val,a.isLt.trans j.isLt⟩ i with
  | none => simp
  | some u =>
    by_cases b : u < j
    · rw [sum_eq_single u]
      · simp [b]
      · intro t _ ne
        simp [Ne.symm ne]
      · simp
    · have n (t : Fin q) : ¬(some u = some t ∧ t < j) := by
        rintro ⟨e,k⟩
        exact b (Option.some.inj e ▸ k)
      simp only [if_neg (n _),sum_const_zero]
      exact zero_le_one

theorem expected (priced : ∀ a : Fin j.val, ∀ t, μ.ev (v.scored j a t) ≤ rootRate * μ.ev (v.delta j a t)) :
    μ.ev (v.count j) ≤ (j.val:ℚ)*rootRate := by
  unfold count
  rw [evsum μ (fun a i => ∑ t, v.scored j a t i)]
  have cap (b : Fin j.val) : μ.ev (fun i => ∑ t, v.scored j b t i) ≤ rootRate := by
    rw [evsum μ (v.scored j b)]
    refine (sum_le_sum (fun t _ => priced b t)).trans ?_
    rw [←mul_sum,←evsum μ (v.delta j b)]
    have h := (RootGame.mono μ (v.unique j b)).trans_eq (RootGame.const μ 1)
    exact (mul_le_mul_of_nonneg_left h rates.2.1).trans_eq (mul_one _)
  exact (sum_le_sum (fun b _ => cap b)).trans_eq (by simp [nsmul_eq_mul])
#print axioms expected
end Trace

namespace Trace
variable (v : Trace I q)
def totalCost (i : I) := ∑ j, v.cost j i
structure Valid : Prop where
  priced : ∀ (j : Fin q) (a : Fin j.val) t, μ.ev (v.scored j a t) ≤ rootRate * μ.ev (v.delta j a t)
  late : ∀ j, μ.ev (v.cost j) ≤ (7 + μ.ev (v.count j))*atom
theorem expense (h : v.Valid μ) : μ.ev v.totalCost ≤ charge q := by
  have hq (j : Fin q) : μ.ev (v.cost j) ≤ (7 + (j.val:ℚ)*rootRate)*atom :=
    (h.late j).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (v.expected μ j (h.priced j))) (by unfold atom; positivity))
  unfold totalCost charge
  rw [evsum μ v.cost]
  refine (sum_le_sum (fun j _ => hq j)).trans_eq ?_
  rw [←sum_mul,sum_add_distrib,←sum_mul,prior_sum]
  simp [nsmul_eq_mul]
#print axioms expense
end Trace
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
