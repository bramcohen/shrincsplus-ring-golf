import Uniform2752ReaderRows
import Uniform2752ReaderMachine
import Uniform2752ReaderPlaceLive

/-!
# A concrete `RowData` for the four reader rows (R1, audit 8 item (i))

ReaderAssembly §2, MachineReader §2.1, UpperLaw §3.1. The upper input `e` at an address is

  `UpIn = (layer, tree number, last three endpoints at every leaf, judge address, carry)`.

* **Endpoints** are read from the normalized table at the distinguished chain coordinates
  `d0 k := (allSched 0).d0 k`: the endpoint of chain `c` of leaf `lf` of tree `t` at layer `l` is
  `chainNodeOf` of the reply at its last step `widthL l c − 2`. Every chain step is a cell of the
  common class `G`, so these coordinates lie in `fixed`, hence in every higher set
  (`upperHiTop ⊆ upperHiSuffix ⊆ upperHiBranch ⊆ upperHiLeaf`). After placement the physical reply
  at the last physical step is the word at its distinguished cell (`all_placed`), so the endpoints
  read here are the physical endpoints, for every key and raw table.
* **Tree number and judge** follow MachineReader §2.1's table: HT2 `d` with judge `(3, d, 0)`;
  HT1 `c + 512 d` with `(2, c, d)`; HT0 `b + 1024 (c + 512 d)` with `(1, b, c + 512 d)`.
* **Carry**: the incoming carry word at the call (the eight bytes at `0x18f0`, UpperInputs §5.3),
  chosen among the successful signs whose normalized table restricts to the given reading
  (`carryAt`, default `0`). That this choice does not depend on the sign (the local comparison of
  UpperLaw §3.2) is not used here; it is needed by the first-pass facts.
* **Zeros**: the pairs `(e, block)` at a completed zero return (`ZeroReturn`, earlier paid visits
  included) of the call for this tree in any successful sign on any raw table, key, message and
  normalized table, with `e` the extracted input and `block` the normalized block at the address.
* **Owner**: `carry0` is the HT0 carry into the owner by the same choice; `exitOne` is supplied
  (the isolated zero-base search of Rebase §4).

Parameters (`View`): the physical table `phys ρ sk y`, the tree-number and carry readouts of a machine
state at a call, and the owner exit test. Hypothesis `hD`: every distinguished chain cell is in `D`.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace Uniform2752.Reader.RowDataC
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752 Alias29.U2752.Signer.Scan
open Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reader.Rows
open Uniform2752.Reader.Machine
open Uniform2752.Reader.PlaceLayers (allSched total idxL chainsL widthL)
open Alias29.Images.FieldTree (chainNodeOf)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.MaskClasses (G2752 inG)
noncomputable section

/- The classifier is never unfolded here: every fact about it comes from its lemmas. Keeping it
irreducible stops `whnf` of a membership in `G2752` from evaluating it on a free query. -/
attribute [local irreducible] Alias29.U2752.PacketClassifier.classifyQuery

variable {D : Finset Query}

/-! ### Distinguished chain cells are held fixed -/

theorem chain_G (q : Query) {l t lf c st : ℕ} (he : classifyQuery q = .wotsChain l t lf c st) :
    q ∈ G2752 := by
  rw [G2752, Set.mem_setOf_eq, he]
  trivial

theorem d0_class (k : ℕ) (hk : k < total) :
    ∃ l t lf c st, classifyQuery ((allSched 0).d0 k) = .wotsChain l t lf c st := by
  obtain ⟨l, t, lf, c, st, ends, n, e, _, _, hl, ht, hlf, hc, hst⟩ :=
    Uniform2752.Reader.PlaceLive.tp_index 0 k hk (fun _ => 0)
  refine ⟨l, t, lf, c, st, ?_⟩
  show classifyQuery ((allSched 0).tp k (fun _ => 0)) = _
  rw [e]
  exact Uniform2752.Reader.PlaceLive.classify_stepL l t lf c st ends n hl ht hlf hc hst

theorem layoutDeep_fixed :
    (layoutDeep D).fixed = {q : D | q.1 ∈ Alias29.U2752.MaskClasses.classes2752.G} := rfl

theorem fixedDeep (q : D) (h : q.1 ∈ Alias29.U2752.MaskClasses.classes2752.G) :
    q ∈ (layoutDeep D).fixed := by
  rw [layoutDeep_fixed, Set.mem_setOf_eq]
  exact h

variable (hD : ∀ k, k < total → (allSched 0).d0 k ∈ D)

/-- The distinguished cell of class `k`, as a fixed cell of `D`. -/
def d0Cell (k : ℕ) (hk : k < total) : D := ⟨(allSched 0).d0 k, hD k hk⟩

theorem d0Cell_fixed (k : ℕ) (hk : k < total) : d0Cell hD k hk ∈ (layoutDeep D).fixed := by
  obtain ⟨l, t, lf, c, st, e⟩ := d0_class k hk
  exact fixedDeep _ (chain_G _ e)

/-! ### Endpoint extraction -/

/-- The endpoint at class `k` read from a reading `r` of a set containing the fixed cells. -/
def endAt (Hi : Set D) (hi : (layoutDeep D).fixed ⊆ Hi) (r : Hi → Ans) (k : ℕ) : Alias29.Images.FieldTree.Node :=
  if hk : k < total then chainNodeOf (r ⟨d0Cell hD k hk, hi (d0Cell_fixed hD k hk)⟩) else 0

/-- The last three endpoints of leaf `lf` of tree `t` at layer `l`. -/
def ends3 (Hi : Set D) (hi : (layoutDeep D).fixed ⊆ Hi) (r : Hi → Ans) (l t lf : ℕ) : Fin 3 → Alias29.Images.FieldTree.Node :=
  fun i => endAt hD Hi hi r
    (idxL l t lf (chainsL l - 3 + i) (widthL l (chainsL l - 3 + i) - 2))

/-- The upper input of UpperLaw §3.1. -/
structure UpIn where
  layer : ℕ
  number : ℕ
  ends : ℕ → Fin 3 → Alias29.Images.FieldTree.Node
  judge : ℕ × ℕ × ℕ
  carry : BitVec 64

/-- The machine-level parameters of the concrete rows. -/
structure View (D : Finset Query) where
  phys : Alias29.U2754.Images.RawTable → SecretKey → (D → Ans) → Hash
  treeOf : Attached.Layer → MachineState → ℕ
  carryOf : MachineState → BitVec 64
  exitOne : ∀ p : P, BitVec 64 → ((layoutDeep D).leaf.J p → Ans) → Prop

variable (V : View D)

/-- A successful sign whose normalized table reads `r` on `Hi` calls tree `n` of layer `l` with
carry `w`. -/
def CarryWit (l : Attached.Layer) (n : ℕ) (Hi : Set D) (r : Hi → Ans) (w : BitVec 64) : Prop :=
  ∃ ρ sk m y i j, restrict Hi y = r ∧ Success (V.phys ρ sk y) sk m ∧
    Invocation l (V.phys ρ sk y) sk m i j ∧ V.treeOf l (stateAt (V.phys ρ sk y) sk m i) = n ∧
    V.carryOf (stateAt (V.phys ρ sk y) sk m i) = w

open Classical in
def carryAt (l : Attached.Layer) (n : ℕ) (Hi : Set D) (r : Hi → Ans) : BitVec 64 :=
  if h : ∃ w, CarryWit V l n Hi r w then Classical.choose h else 0

theorem fixed_top' (L : Layout D) : L.fixed ⊆ upperHiTop L := fun _ h => h
theorem fixed_suffix' (L : Layout D) : L.fixed ⊆ upperHiSuffix L := fun _ h => Or.inl h
theorem fixed_branch' (L : Layout D) : L.fixed ⊆ upperHiBranch L := fun _ h => Or.inl (Or.inl h)
theorem fixed_leaf' (L : Layout D) : L.fixed ⊆ upperHiLeaf L := fun _ h => Or.inl (Or.inl (Or.inl h))
theorem branch_leaf' (L : Layout D) : upperHiBranch L ⊆ upperHiLeaf L := fun _ h => Or.inl h
theorem fixed_top : (layoutDeep D).fixed ⊆ upperHiTop (layoutDeep D) := fixed_top' _
theorem fixed_suffix : (layoutDeep D).fixed ⊆ upperHiSuffix (layoutDeep D) := fixed_suffix' _
theorem fixed_branch : (layoutDeep D).fixed ⊆ upperHiBranch (layoutDeep D) := fixed_branch' _
theorem fixed_leaf : (layoutDeep D).fixed ⊆ upperHiLeaf (layoutDeep D) := fixed_leaf' _

def numTop (t : Fin 412) : ℕ := t.val
def numSuf (s : Tail) : ℕ := s.1.val + 512 * s.2.val
def numBr (b : Branch) : ℕ := b.1.val + 1024 * numSuf b.2
def numOwner (p : P) : ℕ := p.1.val + 512 * numBr p.2

def eTop (r : upperHiTop (layoutDeep D) → Ans) (t : Fin 412) : Option UpIn :=
  some ⟨2, numTop t, ends3 hD _ fixed_top r 2 (numTop t), (3, t.val, 0),
    carryAt V .ht2 (numTop t) _ r⟩

def eSuf (r : upperHiSuffix (layoutDeep D) → Ans) (s : Tail) : Option UpIn :=
  some ⟨1, numSuf s, ends3 hD _ fixed_suffix r 1 (numSuf s), (2, s.1.val, s.2.val),
    carryAt V .ht1 (numSuf s) _ r⟩

def eBr (r : upperHiBranch (layoutDeep D) → Ans) (b : Branch) : Option UpIn :=
  some ⟨0, numBr b, ends3 hD _ fixed_branch r 0 (numBr b), (1, b.1.val, numSuf b.2),
    carryAt V .ht0 (numBr b) _ r⟩

/-! ### Zero sets -/

def zTop (t : Fin 412) : Set (UpIn × ((layoutDeep D).top.J t → Ans)) :=
  {pe | ∃ ρ sk m y i j, ZeroReturn .ht2 (V.phys ρ sk y) sk m i j ∧
    V.treeOf .ht2 (stateAt (V.phys ρ sk y) sk m i) = numTop t ∧
    eTop hD V (restrict _ y) t = some pe.1 ∧ pe.2 = fun j => y ((layoutDeep D).top.block t j)}

def zSuf (s : Tail) : Set (UpIn × ((layoutDeep D).suffix.J s → Ans)) :=
  {pe | ∃ ρ sk m y i j, ZeroReturn .ht1 (V.phys ρ sk y) sk m i j ∧
    V.treeOf .ht1 (stateAt (V.phys ρ sk y) sk m i) = numSuf s ∧
    eSuf hD V (restrict _ y) s = some pe.1 ∧ pe.2 = fun j => y ((layoutDeep D).suffix.block s j)}

def zBr (b : Branch) : Set (UpIn × ((layoutDeep D).branch.J b → Ans)) :=
  {pe | ∃ ρ sk m y i j, ZeroReturn .ht0 (V.phys ρ sk y) sk m i j ∧
    V.treeOf .ht0 (stateAt (V.phys ρ sk y) sk m i) = numBr b ∧
    eBr hD V (restrict _ y) b = some pe.1 ∧ pe.2 = fun j => y ((layoutDeep D).branch.block b j)}

/-! ### The record -/

/-- The concrete `RowData`. -/
def rowData : RowData D where
  TI := UpIn
  eTop := eTop hD V
  eSuf := eSuf hD V
  eBr := eBr hD V
  zTop := zTop hD V
  zSuf := zSuf hD V
  zBr := zBr hD V
  CT := BitVec 64
  carry0 r p := carryAt V .ht0 (numBr p.2) _ (fun d => r ⟨d.1, fixed_leaf_of d⟩)
  exitOne := V.exitOne
where
  /-- The HT0 carry into the owner is read on the branch higher set, inside `upperHiLeaf`. -/
  fixed_leaf_of (d : upperHiBranch (layoutDeep D)) : d.1 ∈ upperHiLeaf (layoutDeep D) :=
    branch_leaf' _ d.2

/-- The four rows. -/
def Ut := Rows.Ut (rowData hD V)
def Us := Rows.Us (rowData hD V)
def Ub := Rows.Ub (rowData hD V)
def Uo := Rows.Uo (rowData hD V)

/-! ### What the rows say -/

/-- Every upper address is enabled. -/
theorem Ut_enabled (t : Fin 412) (y : D → Ans) : (Ut hD V).enabled t y := by
  show (eTop hD V (restrict _ y) t).isSome = true
  rfl

/-- The top row's W* is a completed zero return of HT2 tree `t` in some successful sign, with the
same extracted input and the same normalized block. -/
theorem Ut_W_iff (t : Fin 412) (y : D → Ans) :
    (Ut hD V).W t y ↔ ∃ e, eTop hD V (restrict _ y) t = some e ∧
      (e, fun j => y ((layoutDeep D).top.block t j)) ∈ zTop hD V t :=
  upperRow_W_iff _ _ _ _ _ t y

/-- A completed zero return of HT2 tree `t` in a successful sign is a W* event of the top row at the
normalized table of that sign. -/
theorem Ut_W_of_zero (t : Fin 412) (ρ : Alias29.U2754.Images.RawTable) (sk : SecretKey) (m : Message)
    (y : D → Ans) (i j : ℕ) (hz : ZeroReturn .ht2 (V.phys ρ sk y) sk m i j)
    (ht : V.treeOf .ht2 (stateAt (V.phys ρ sk y) sk m i) = numTop t) : (Ut hD V).W t y := by
  rw [Ut_W_iff]
  exact ⟨_, rfl, ρ, sk, m, y, i, j, hz, ht, rfl, rfl⟩

theorem Us_W_of_zero (s : Tail) (ρ : Alias29.U2754.Images.RawTable) (sk : SecretKey) (m : Message)
    (y : D → Ans) (i j : ℕ) (hz : ZeroReturn .ht1 (V.phys ρ sk y) sk m i j)
    (ht : V.treeOf .ht1 (stateAt (V.phys ρ sk y) sk m i) = numSuf s) : (Us hD V).W s y := by
  rw [Us, Rows.Us, upperRow_W_iff]
  exact ⟨_, rfl, ρ, sk, m, y, i, j, hz, ht, rfl, rfl⟩

theorem Ub_W_of_zero (b : Branch) (ρ : Alias29.U2754.Images.RawTable) (sk : SecretKey) (m : Message)
    (y : D → Ans) (i j : ℕ) (hz : ZeroReturn .ht0 (V.phys ρ sk y) sk m i j)
    (ht : V.treeOf .ht0 (stateAt (V.phys ρ sk y) sk m i) = numBr b) : (Ub hD V).W b y := by
  rw [Ub, Rows.Ub, upperRow_W_iff]
  exact ⟨_, rfl, ρ, sk, m, y, i, j, hz, ht, rfl, rfl⟩

/-- The owner's W* is the failure of the supplied isolated exit test at the HT0 carry and the
normalized owner block. -/
theorem Uo_W_iff' (p : P) (y : D → Ans) :
    (Uo hD V).W p y ↔ ¬ V.exitOne p ((rowData hD V).carry0 (restrict _ y) p)
      (fun j => y ((layoutDeep D).leaf.block p j)) :=
  Rows.Uo_W_iff (rowData hD V) p y

/-- The endpoint read at class `k` is the physical endpoint after placement, for every key. -/
theorem endAt_placed (Hi : Set D) (hi : (layoutDeep D).fixed ⊆ Hi) (y : D → Ans) (yQ : Query → Ans)
    (hy : ∀ d : D, yQ d.1 = y d) (sk : SecretKey) (k : ℕ) (hk : k < total)
    (hd0 : (allSched sk).d0 k = (allSched 0).d0 k) :
    endAt hD Hi hi (restrict Hi y) k =
      chainNodeOf ((allSched sk).placeUpTo (allSched sk).n yQ
        ((allSched sk).tp k ((allSched sk).placeUpTo (allSched sk).n yQ))) := by
  rw [Uniform2752.Reader.PlaceLayers.all_placed sk yQ k hk, hd0]
  unfold endAt
  rw [dif_pos hk]
  show chainNodeOf (y (d0Cell hD k hk)) = chainNodeOf (yQ ((allSched 0).d0 k))
  rw [← hy]
  rfl

#print axioms rowData
#print axioms Ut_W_of_zero
#print axioms Us_W_of_zero
#print axioms Ub_W_of_zero
#print axioms Uo_W_iff'
#print axioms endAt_placed
end
end Uniform2752.Reader.RowDataC
