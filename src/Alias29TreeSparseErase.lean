import Alias29TreeSparseTools
import Alias29TreeKeyLeaf
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
namespace Sparse
structure Chain (run : Run) : Prop where
  zero : ∀ st x, run st 0 x = pure x
  add : ∀ a b st x, run st (a + b) x = run st a x >>= fun y => run (st + a) b y

theorem low (lf c : Nat) : Chain (htChainM 3 0 lf c) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro a
  induction a with
  | zero => intro b st x; simp [htChainM]
  | succ a ih =>
    intro b st x
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem high (lf c : Nat) (es : List Node) : Chain (foldChainM 3 0 lf c es) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro a
  induction a with
  | zero => intro b st x; simp [foldChainM]
  | succ a ih =>
    intro b st x
    rw [Nat.succ_add]
    simp only [foldChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

variable {α β : Type}

/-- Forgetting auxiliary data commutes with any continuation. -/
def Erases (a : OracleComp HashSpec α) (f : α → β) (b : OracleComp HashSpec β) : Prop :=
  ∀ {δ : Type} (k : β → OracleComp HashSpec δ), (b >>= k) = (a >>= fun x => k (f x))

theorem Erases.seq {a : Nat → OracleComp HashSpec α} {b : Nat → OracleComp HashSpec β} {f : α → β}
    (e : ∀ i, Erases (a i) f (b i)) (n i : Nat) : Erases (seqM a n i) (List.map f) (seqM b n i) := by
  induction n generalizing i with
  | zero => intro δ k; simp [seqM]
  | succ n ih =>
    intro δ k
    rw [seqM, seqM, bind_assoc, bind_assoc, e i]
    refine bind_congr fun x => ?_
    rw [bind_assoc, bind_assoc, ih (i + 1)]
    simp only [pure_bind, List.map_cons]

theorem erase_save {run : Run} (hr : Chain run) (x : Node) (i : Nat) :
    Erases (saveM run x) (fun p => (p.1, p.1)) (do
      let mid ← run 0 (htW 3 - 1 - (([] : List Nat).getD i 0)) x
      let fin ← run (htW 3 - 1 - (([] : List Nat).getD i 0)) (([] : List Nat).getD i 0) mid
      pure (fin, mid)) := by
  intro δ k
  simp only [List.getD_nil, Nat.sub_zero, hr.zero, pure_bind, saveM, bind_assoc]
  have e : htW 3 - 1 = 8 + (8 + (8 + (8 + (8 + 2)))) := rfl
  rw [e, hr.add 8, bind_assoc]
  refine bind_congr fun a => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun b => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun c => ?_
  rw [hr.add 8, bind_assoc]
  refine bind_congr fun d => ?_
  rw [hr.add 8, bind_assoc]

theorem erase_leaf (lf : Nat) (co : List Nat) :
    Erases (leafM lf co) Prod.fst (htLeafM 3 0 lf co []) := by
  intro δ k
  unfold leafM htLeafM
  rw [bind_assoc, bind_assoc, Erases.seq (fun c => erase_save (low lf c) (startOf co lf c) c)]
  refine bind_congr fun cs => ?_
  simp only [List.map_map, Function.comp_def]
  rw [bind_assoc, bind_assoc, Erases.seq (fun c => erase_save (high lf c (cs.map Prod.fst)) (startOf co lf c) c)]
  refine bind_congr fun ts => ?_
  simp only [List.map_map, List.map_append, Function.comp_def, bind_assoc, pure_bind]

theorem projection (lf : Nat) (co : List Nat) :
    (fun r => Tree.fromNode r.1.1) <$> leafM lf co = Tree.fullNode lf co := by
  unfold Tree.fullNode
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp,erase_leaf]
  rfl
end Sparse

#print axioms Sparse.projection

end Alias29.Images.FieldTree
