import Alias29SrExecution
import Alias29SrRef5
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree FieldTree.Sr
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 140000

def coefficients (sk : SecretKey) (h : Hash) (i : Nat) :=
  evalWithAnswerFn h (coefsM (seed128 sk) 3 0 (i/12))

def topLeaf (sk : SecretKey) (h : Hash) (i : Nat) :=
  (evalWithAnswerFn h (htLeafM 3 0 i (coefficients sk h i) [])).1

def topLeaves (sk : SecretKey) (h : Hash) := (List.range 412).map (topLeaf sk h)

theorem evalNodes (d : Routines) (h : Hash) (k i : Nat) (co : List Nat) (xs : List Value)
    (warm : i%12 ≠ 0 → co = evalWithAnswerFn h (d.coeff (i/12))) :
    evalWithAnswerFn h (d.loop k i co xs) = xs ++ (List.range' i k).map
      (fun j => evalWithAnswerFn h (d.node j (evalWithAnswerFn h (d.coeff (j/12))))) := by
  induction k generalizing i co xs with
  | zero => simp [Routines.loop]
  | succ k ih =>
    have p : evalWithAnswerFn h (d.prepare i co) = evalWithAnswerFn h (d.coeff (i/12)) := by
      unfold Routines.prepare
      split
      · rfl
      · exact warm (by assumption)
    rw [Routines.loop,evalWithAnswerFn_bind,p,evalWithAnswerFn_bind,ih, List.range'_succ, List.map_cons,
      List.append_assoc,List.singleton_append]
    intro hn
    rw [show (i+1)/12=i/12 by omega]

theorem evalLoop (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h ((topOps sk fullNode).loop 412 0 [] []) =
      (topLeaves sk h).map fromNode := by
  rw [evalNodes _ _ _ _ _ _ (by simp),List.nil_append,←List.range_eq_range',topLeaves,List.map_map]
  apply List.map_congr_left
  intro i _
  change evalWithAnswerFn h (fullNode i (coefficients sk h i)) = fromNode (topLeaf sk h i)
  rw [fullNode,evalWithAnswerFn_map];rfl

theorem evalTree (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h (publicTree sk) =
      Option.map (fun p => (topWord p.1,topWord p.2))
       (evalWithAnswerFn h (searchM (htCtx 3 0 (topLeaves sk h)) (htShape 3) 9)) := by
  rw [publicTree,evalWithAnswerFn_map,root,Routines.compute,evalWithAnswerFn_bind,evalLoop,
    searchTop,evalWithAnswerFn_map,List.map_map,show toNode ∘ fromNode = id from funext to_from,
    List.map_id,SearchP.searchP_eq,Option.map_map]
  rfl
#print axioms evalTree
end
end Alias29.Images.Tree
