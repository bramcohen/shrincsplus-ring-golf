import Alias29TreeSparseLeaf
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
open SparsePad (W Context row)
open FtsOwn (Nd)
open SparseAt (addr)
def Sparse.read (s : Sparse.Slots) (c i : Nat) : Node := (s.getD c []).getD i 0
def InChain (n : Node) := n.toNat < HI_A * 2 ^ 121
theorem zero_chain : InChain 0 := by unfold InChain;decide
theorem getD_in {L : List Node} (z : InChain 0) (h : ∀ n ∈ L, InChain n) (k : Nat) :
    InChain (L.getD k 0) := by
  by_cases hk : k < L.length
  · rw [getD_elem _ _ hk];exact h _ (List.getElem_mem ..)
  · rw [getD_default _ _ (by omega)];exact z

theorem start_in (cs : List Nat) (lf i : Nat) : InChain (startOf cs lf i) := by
  unfold InChain startOf
  have e := polyAt_lt (L_MAX * (lf % 12) + i + 1) cs
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_trans e (by decide : P_F < 2 ^ 129))]
  exact lt_trans e (by decide)

theorem chain_in (a : BitVec 256) : InChain (chainNodeOf a) := by
  have h := (a.extractLsb' 0 121).isLt
  have r := Nat.mod_lt (a.extractLsb' 128 64).toNat (by decide : 0 < HI_A)
  unfold InChain chainNodeOf
  rw [BitVec.toNat_ofNat]
  unfold HI_A at *
  omega

theorem htChain_in (l tr lf i n j : Nat) (x : Node) (h : InChain x) :
    PathInv InChain (htChainM l tr lf i j n x) := by
  induction n generalizing x j with
  | zero => exact h
  | succ n ih =>
    rw [htChainM]
    exact (Out.all _).bind (fun a _ => ih _ _ (chain_in a))
theorem foldChain_in (l tr lf i : Nat) (es : List Node) (n j : Nat) (x : Node) (h : InChain x) :
    PathInv InChain (foldChainM l tr lf i es j n x) := by
  induction n generalizing x j with
  | zero => exact h
  | succ n ih =>
    rw [foldChainM]
    exact (Out.all _).bind (fun a _ => ih _ _ (chain_in a))
theorem lv_pure {α : Type} {x : α} {P : α → Prop} (h : P x) : PathInv P (pure x) := h
theorem lv_seq' {α : Type} {P : α → Prop} {f : Nat → OracleComp HashSpec α} (_ : α) (n i : Nat)
    (r : ∀ j, PathInv P (f j)) : PathInv (fun xs => xs.length = n ∧ ∀ y ∈ xs, P y) (seqM f n i) := by
  induction n generalizing i with
  | zero => rw [seqM]; exact lv_pure (by simp)
  | succ n ih =>
    rw [seqM]
    refine (r _).bind fun x hx => (ih _).bind fun xs hxs => lv_pure ?_
    simp [hx,hxs.1];exact hxs.2
def validHist (x : Node × List Node) := ∀ n ∈ x.2, InChain n

theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → PathInv InChain (run j n x))
    (x : Node) (hx : InChain x) : PathInv validHist (Sparse.saveM run x) := by
  refine PathInv.bind (h _ _ _ hx) fun a ha => PathInv.bind (h _ _ _ ha) fun b hb =>
    PathInv.bind (h _ _ _ hb) fun c hc => PathInv.bind (h _ _ _ hc) fun d hd =>
    PathInv.bind (h _ _ _ hd) fun e he => PathInv.bind (h _ _ _ he) fun y hy => lv_pure ?_
  simp [validHist,hx,ha,hb,hc,hd,he,hy]

abbrev Res := (Node × List Node) × Sparse.Slots
def slotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (addr lf c k) (Sparse.read cache c k)

abbrev lowSave (lf : Nat) (cs : List Nat) (c : Nat) :=
  Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
abbrev highSave (lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  Sparse.saveM (foldChainM 3 0 lf c es) (startOf cs lf c)

theorem asPath {α : Type} {P : α → Prop} {x : OracleComp HashSpec α} (h : PathInv P x) : PathInv P x := h


theorem validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i m : Nat}
    {P : MachineState → Hist → ExecCost → Prop} {t : MachineState}
    (h : SimRun Sign.image t (seqM f n i) m P) (r : ∀ j, PathInv validHist (f j)) :
    SimRun Sign.image t (seqM f n i) m (fun u xs c => P u xs c ∧ ∀ x ∈ xs, validHist x) :=
  (h.inv (asPath (lv_seq' (f := f) (P := validHist) (0,[]) n i r))).conseq le_rfl fun _ _ _ a _ => ⟨a.1,a.2.2⟩

#print axioms validLoop

end Alias29.Images.FieldTree
