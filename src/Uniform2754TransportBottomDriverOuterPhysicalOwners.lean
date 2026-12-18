import Uniform2754TransportBottomDriverOuterPhysicalTargets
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
structure Slots (K I : Type) (q : ℕ) where
  finalAt : Fin q → I → Option K
  middle : Fin q → I → Option K
  input : Fin q → I → Ans
  target : Fin q → I → Target
  read : Fin q → I → Ans
  exclusive : ∀ t i k, finalAt t i = some k → middle t i = none
  first : ∀ t u i k, finalAt t i = some k → finalAt u i = some k → t = u
namespace Slots
variable (s : Slots K I q)
def link (a t : Fin q) (i : I) := ∃ k, s.finalAt t i = some k ∧
  (a = t ∨ a < t ∧ s.middle a i = some k)
def owner (a : Fin q) (i : I) := if h : ∃ t, s.link a t i then some h.choose else none
theorem unique {a t u : Fin q} {i : I} (l : s.link a t i) (r : s.link a u i) : t = u := by
  obtain ⟨k,b,h⟩ := l
  obtain ⟨m,c,d⟩ := r
  rcases h with e|⟨_,v⟩ <;> rcases d with f|⟨_,w⟩
  · exact e.symm.trans f
  · subst t
    rw [s.exclusive _ _ _ b] at w
    contradiction
  · subst u
    rw [s.exclusive _ _ _ c] at v
    contradiction
  · rw [Option.some.inj (v.symm.trans w)] at b
    exact s.first _ _ _ _ b c
theorem owned (a t : Fin q) (i : I) : s.owner a i = some t ↔ s.link a t i := by
  unfold owner
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun r => congrArg some (s.unique h.choose_spec r)⟩
  · rename_i h
    exact ⟨fun e => (nomatch e),fun r => (h ⟨t,r⟩).elim⟩
def success (t : Fin q) (i : I) := s.read t i ∈ candidates (s.target t i)
def trace (c : Fin q → I → ℚ) : Trace I q := ⟨s.owner,s.success,c⟩
#print axioms owned
end Slots

open _root_.Alias29.Shortage (Ans)
variable {K : Type}
namespace Slots
variable (s : Slots K I q) (r : Fin q → I → Ans → I)
structure Predicts : Prop where
  last : ∀ a t i y, a ≤ t → s.finalAt a (r t i y) = s.finalAt a i
  middle : ∀ a t i y, a < t → s.middle a (r t i y) = s.middle a i
  input : ∀ a t i y, a < t → s.input a (r t i y) = s.input a i
  goal : ∀ a t i y, a ≤ t → s.target a (r t i y) = s.target a i
  before : ∀ a t i y, a < t → s.read a (r t i y) = s.read a i
  now : ∀ t i y, s.read t (r t i y) = y
variable (p : s.Predicts r)
include p
theorem link_eq (a t u : Fin q) (e : t ≤ u) (i : I) (y : Ans) :
    s.link a t (r u i y) ↔ s.link a t i := by
  by_cases b : a < t
  · simp only [link,p.last _ _ _ _ e,p.middle _ _ _ _ (b.trans_le e)]
  simp only [link,b,false_and,p.last _ _ _ _ e]
theorem prior (c : Fin q → I → ℚ) (j : Fin q) (a : Fin j.val) (t : Fin q) (i : I) (y : Ans) :
    (s.trace c).delta j a t (r t i y) = (s.trace c).delta j a t i := by
  simp only [Trace.delta,trace,s.owned,s.link_eq r p _ _ _ le_rfl]
theorem output (t : Fin q) (i : I) (y : Ans) :
    s.success t (r t i y) → y ∈ candidates (s.target t i) := by
  simp only [success,p.now,p.goal t t i y le_rfl,imp_self]
#print axioms prior
end Slots
end Expense
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
