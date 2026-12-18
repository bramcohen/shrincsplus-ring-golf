import Uniform2754ImagesPrior
import Alias29RingPlan
namespace Alias29.U2754.Images.Bank
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
open Alias29.Images.Tree.FixedLeaf (Same pureEq bindEq)
open Alias29.Shortage.Final (table on_table)
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 35000
variable (h : Hash)
theorem chainFinal (p q : Info) (a : p.hdr = q.hdr) (b : p.base = q.base)
    (n : ℕ) (w : Bool) (x : Node) :
    (evalWithAnswerFn h (chain p n w x)).final = (evalWithAnswerFn h (chain q n w x)).final := by
  induction n generalizing w x with
  | zero => simp only [chain,evalWithAnswerFn_pure,takeLast]
  | succ n ih =>
    have e : action p w n x = action q w n x := by simp only [action,Info.serial,a,b]
    simp only [chain,evalWithAnswerFn_bind,e,evalWithAnswerFn_map,takeLast]
    exact ih _ _

theorem bodyFinal (p q : Info) (a : p.hdr = q.hdr) (b : p.base = q.base) (u : Begin) :
    (evalWithAnswerFn h (Body p u)).final = (evalWithAnswerFn h (Body q u)).final := by
  have e : u.start p = u.start q := by cases u <;> simp only [Begin.start,Info.serial,a,b]
  simp only [Body,evalWithAnswerFn_bind,e]
  exact chainFinal h p q a b _ _ _

theorem sweepData (p q : Batch) (a : p.hdr = q.hdr) (b : p.layer = q.layer)
    (e : ∀ i, p.input i = q.input i) (n i : ℕ) :
    (evalWithAnswerFn h (p.sweep n i)).data = (evalWithAnswerFn h (q.sweep n i)).data := by
  induction n generalizing i with
  | zero => rw [Batch.sweep,Batch.sweep,evalWithAnswerFn_pure]
  | succ n ih =>
    have c := bodyFinal h (p.spec i) (q.spec i) a
      (by simp only [Batch.spec,Batch.base,b]) (q.input i)
    simp only [Batch.sweep,evalWithAnswerFn_bind,evalWithAnswerFn_map,Batch.extend,e,c,ih]
#print axioms sweepData
end
end Alias29.U2754.Images.Bank
