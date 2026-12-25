import Uniform2754ChainServiceNewTop
import Uniform2753FamilySite
namespace Uniform2753.Service.Top
open Uniform2753.Bridge Uniform2753.Bridge.Tree
open ShrincsGolfCandidate.S2795.FracCodec
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

theorem inRange (q : ℕ) (i : Fin 4) : (targets q).getD i.val 0 < newCT i.val := by
  fin_cases i <;> norm_num [targets,bases,decode,newCT,List.getD] <;> exact Nat.mod_lt _ (by decide)

def digit (q : ℕ) (i : Fin 4) : Fin (newCT i.val) :=
  ⟨(targets q).getD i.val 0,inRange q i⟩

theorem viaDivision (q : ℕ) (i : Fin 4) :
    (digit q i).val = q / (bases.take i.val).prod % newCT i.val := by
  fin_cases i <;> norm_num [digit,targets,bases,decode,newCT,List.getD,Nat.div_div_eq_div_mul]

def param (q : ℕ) (i : Fin 3) (e : Uniform2753.Fold.Row.Ranking i.succ) : Source.Param i :=
  ⟨e,digit q i.succ⟩

theorem recovered {ts : List ℕ} {u : ℕ} (v : valid bases ts = true) (i : Fin 4) :
    (digit (restore ts u) i).val = ts.getD i.val 0 := by
  change (targets (restore ts u)).getD _ _ = _
  rw [(unique (u := u) v).1]

#print axioms viaDivision
#print axioms param
#print axioms recovered
end
end Uniform2753.Service.Top
