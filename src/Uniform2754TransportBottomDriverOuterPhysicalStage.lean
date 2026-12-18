import Uniform2754TransportBottomDriverOuterPhysicalOwners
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
variable {K : Type}
namespace Slots
variable (s : Slots K I q)
def Late (j : Fin q) (i : I) :=
  ∃ a t, a < j ∧ t < j ∧ s.link a t i ∧ s.success t i ∧ s.input a i = s.read j i
def fee (j : Fin q) (i : I) : ℚ := if s.Late j i then 1 else 0
theorem direct {j t : Fin q} {i : I} {k : K}
    (tgt : s.finalAt t i = some k) (h : t < j) (u : s.success t i) (b : s.input t i = s.read j i) :
    s.Late j i := ⟨t,t,h,h,⟨k,tgt,.inl rfl⟩,u,b⟩
theorem ordered {j a t : Fin q} {i : I} {k : K}
    (tgt : s.finalAt t i = some k) (mid : s.middle a i = some k)
    (lt : a < t) (h : t < j) (u : s.success t i) (b : s.input a i = s.read j i) :
    s.Late j i := ⟨a,t,lt.trans h,h,⟨k,tgt,.inr ⟨lt,mid⟩⟩,u,b⟩
variable (c : Fin q → I → ℚ) (r : Fin q → I → Ans → I) (p : s.Predicts r)
include p
theorem assigned (j : Fin q) (i : I) (y : Ans) :
    s.fee j (r j i y) ≤ 1 ∧
      (0 < s.fee j (r j i y) → ∃ a ∈ (s.trace c).live j i, s.input ⟨a.val,a.isLt.trans j.isLt⟩ i = y) := by
  unfold fee
  split
  · rename_i h
    obtain ⟨a,t,l,f,b,d,e⟩ := h
    refine ⟨le_rfl,fun _ => ⟨⟨a.val,l⟩,mem_filter.mpr ⟨mem_univ _,t,?_,f,?_⟩,?_⟩⟩
    · exact (s.owned a t i).mpr ((s.link_eq r p a t j f.le i y).mp b)
    · unfold success at d
      rw [p.before _ _ _ _ f,p.goal _ _ _ _ f.le] at d
      exact d
    rw [p.input _ _ _ _ l,p.now] at e
    exact e
  exact ⟨zero_le_one,fun h => (lt_irrefl _ h).elim⟩
#print axioms assigned

theorem pay (freshRows : ∀ t, fresh μ (r t)) (one : Fin q → Fin 7 → I → ℚ)
    (single : ∀ t a, Single μ (one t a))
    (covers : ∀ t i, c t i ≤ (∑ a, one t a i) + s.fee t i) :
    μ.ev (fun i => ∑ t, c t i) ≤ charge q := by
  exact (s.trace c).pay μ ⟨r,freshRows,s.prior r p c,
    fun t i => ⟨s.target t i,s.output r p t i⟩,one,single,s.fee,
    fun j i a => s.input ⟨a.val,a.isLt.trans j.isLt⟩ i,s.assigned c r p,covers⟩
#print axioms pay

theorem charge_all (freshRows : ∀ t, fresh μ (r t)) (one : Fin q → Fin 7 → I → ℚ)
    (priced : ∀ t a, μ.ev (one t a) ≤ atom)
    (covers : ∀ t i, c t i ≤ (∑ a, one t a i) + s.fee t i) :
    μ.ev (fun i => ∑ t, c t i) ≤ charge q := by
  refine (s.trace c).expense μ ⟨?_,?_⟩
  · intro j a t
    exact (s.trace c).fair_price μ j a t _ (freshRows t) (s.prior r p c j a t)
      (fun i => ⟨s.target t i,s.output r p t i⟩)
  intro j
  exact (s.trace c).stage μ j _ _ (covers j) (priced j)
    ((s.trace c).late μ j _ _ (freshRows j)
      (fun i a => s.input ⟨a.val,a.isLt.trans j.isLt⟩ i) (s.assigned c r p j))
#print axioms charge_all
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
