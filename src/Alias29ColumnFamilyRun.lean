import Alias29ColumnFamilyFts
namespace Alias29.Shortage.Keys.Family.Fts
open ShrincsGolf OracleComp OracleSpec Alias29.Images Alias29.Images.Ring Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option maxRecDepth 3500
set_option maxHeartbeats 500000
set_option exponentiation.threshold 10000

variable {h g : Hash} {p q : Plan} (e : SameAt h g p.hdr) (hd : p.hdr = q.hdr)
  (k : p.key = q.key) (z : p.h = q.h)
theorem sweep {a b : Batch} (eh : SameAt h g a.hdr) (hd : a.hdr = b.hdr)
    (eb : a.base = b.base) (ei : a.input = b.input) (n i : Nat) :
    (evalWithAnswerFn h (a.sweep n i)).data = (evalWithAnswerFn g (b.sweep n i)).data := by
  induction n generalizing i with
  | zero => simp only [Batch.sweep,evalWithAnswerFn_pure]
  | succ n ih =>
    have u := bodyEq (p := a.spec i) (q := b.spec i) eh hd
      (show a.base + (i%2049)*2^14 = b.base + (i%2049)*2^14 by rw [eb]) (b.input i)
    simp only [Batch.sweep,evalWithAnswerFn_bind,evalWithAnswerFn_map,Batch.extend,ei,u,ih]
include e hd k z in
theorem stage (d : Nat → Node) (j : Nat) (hj : j ≤ 45) :
    (evalWithAnswerFn h (p.stage j d).work).data = (evalWithAnswerFn g (q.stage j d).work).data := by
  have ew : (p.stage j d).width = (q.stage j d).width := by simp only [Plan.stage,z]
  rw [Batch.work,Batch.work,ew]
  refine sweep (a:=p.stage j d) (b:=q.stage j d) e hd rfl ?_ _ _
  funext i
  unfold Batch.input
  by_cases u : j < 45
  · simp only [Plan.guardEq u, if_true]; rfl
  · have v : j = 45 := by omega
    subst j
    simp only [if_neg Plan.guardNe]
    change Begin.seed (seedIn p.key) = Begin.seed (seedIn q.key)
    rw [k]
include e hd k z in
theorem rounds (j : Nat) (hj : j ≤ 45) (d : Nat → Node) :
    ((evalWithAnswerFn h (p.rounds j d)) 0).data = ((evalWithAnswerFn g (q.rounds j d)) 0).data := by
  induction j generalizing d with
  | zero =>
    simp only [Plan.rounds,evalWithAnswerFn_map]
    exact stage e hd k z d _ hj
  | succ j ih =>
    simp only [Plan.rounds,evalWithAnswerFn_bind,evalWithAnswerFn_map,Plan.replace,
      Nat.zero_ne_add_one,if_false,stage e hd k z d _ hj]
    exact ih (by omega) _
#print axioms rounds
end
end Alias29.Shortage.Keys.Family.Fts
