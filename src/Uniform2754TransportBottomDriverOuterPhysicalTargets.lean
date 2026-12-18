import Uniform2754TransportBottomDriverOuterPhysicalLate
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

open _root_.Alias29.Shortage (Ans)
namespace Trace
variable (v : Trace I q) (j : Fin q)
def live (i : I) := univ.filter (fun a : Fin j.val =>
  ∃ t, v.owner ⟨a.val,a.isLt.trans j.isLt⟩ i = some t ∧ t < j ∧ v.success t i)
theorem size (i : I) : ((v.live j i).card:ℚ) ≤ v.count j i := by
  have eq : ((v.live j i).card:ℚ) = ∑ a : Fin j.val, (if a ∈ v.live j i then (1:ℚ) else 0) := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  rw [eq]
  apply sum_le_sum
  intro a _
  have nn (t : Fin q) (_ : t ∈ (@univ (Fin q) _)) : 0 ≤ v.scored j a t i := by
    unfold scored delta
    split_ifs <;> decide
  split
  · rename_i h
    obtain ⟨t,e,lt,b⟩ := (mem_filter.mp h).2
    refine le_trans ?_ (single_le_sum nn (mem_univ t))
    simp [scored,delta,e,lt,b]
  exact sum_nonneg nn
theorem late (m : I → ℚ) (r : I → Ans → I) (law : fresh μ r)
    (mark : I → Fin j.val → Ans)
    (bad : ∀ i y, m (r i y) ≤ 1 ∧ (0 < m (r i y) → ∃ a ∈ v.live j i, mark i a = y)) :
    μ.ev m ≤ μ.ev (v.count j)*atom := by
  apply by_set μ m (v.count j) r law
  intro i
  refine ⟨(v.live j i).image (mark i), (Nat.cast_le.mpr card_image_le).trans (v.size j i),?_⟩
  intro y
  split
  · exact (bad i y).1
  rename_i h
  exact le_of_not_gt (fun p => h (mem_image.mpr ((bad i y).2 p)))
#print axioms late
end Trace

open _root_.Alias29.Shortage (Ans)
def Single (m : I → ℚ) := ∃ r : I → Ans → I, fresh μ r ∧
    ∀ i, ∃ a : Ans, ∀ y, m (r i y) ≤ 1 ∧ (0 < m (r i y) → y = a)
theorem single_price (m : I → ℚ) (s : Single μ m) : μ.ev m ≤ atom := by
  obtain ⟨r,h,b⟩ := s
  have u := by_set μ m (fun _ => 1) r h (by
    intro i
    obtain ⟨a,f⟩ := b i
    refine ⟨{a},by simp,?_⟩
    intro y
    split
    · exact (f y).1
    rename_i e
    exact le_of_not_gt (fun p => e (mem_singleton.mpr ((f y).2 p))))
  simpa only [RootGame.const,one_mul] using u
namespace Trace
variable (v : Trace I q)
structure Witness where
  reset : Fin q → I → Ans → I
  acts : ∀ t, fresh μ (reset t)
  before : ∀ (j : Fin q) (a : Fin j.val) t i y, v.delta j a t (reset t i y) = v.delta j a t i
  target : ∀ t i, ∃ u : Target, ∀ y, v.success t (reset t i y) → y ∈ candidates u
  one : Fin q → Fin 7 → I → ℚ
  singles : ∀ t a, Single μ (one t a)
  lag : Fin q → I → ℚ
  mark : ∀ j : Fin q, I → Fin j.val → Ans
  assigned : ∀ t i y, lag t (reset t i y) ≤ 1 ∧
    (0 < lag t (reset t i y) → ∃ a ∈ v.live t i, mark t i a = y)
  covers : ∀ t i, v.cost t i ≤ (∑ l, one t l i) + lag t i
theorem pay (a : v.Witness μ) : μ.ev v.totalCost ≤ charge q := by
  refine v.expense μ ⟨?_,?_⟩
  · intro j b t
    exact v.fair_price μ j b t _ (a.acts t) (a.before j b t) (a.target t)
  intro j
  exact v.stage μ j _ _ (a.covers j) (fun l => single_price μ _ (a.singles j l))
    (v.late μ j _ _ (a.acts j) (a.mark j) (a.assigned j))
#print axioms pay
end Trace
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
