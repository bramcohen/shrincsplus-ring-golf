import VerifierPassingBlocks
import VerifierTreeHead2752

/-! Reconstruct one layer's two input children for the tree. The
reference depends on the digest, signature, incoming pair and HASH. -/
namespace Alias29.U2752.Verifier
open ShrincsGolf OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
set_option autoImplicit false

namespace LayerBudget
/-- A packet description with no machine-state argument. -/
def packet (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (v : Uniform2752.CountScreen.Draw.Entry l.val) : Leaf.Packet :=
  let xs := PairsEnd.endpoints h a w l v
  ⟨l,DrawEntry.tree a l,DrawEntry.leaf a l,w.leafNonce l,
    xs (Leaf.first l),xs (Leaf.first l+1),xs (Leaf.first l+2)⟩

def node (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (v : Uniform2752.CountScreen.Draw.Entry l.val) :=
  LeafAnswer.node l (evalWithAnswerFn h (packet h a w l v).run)

end LayerBudget

namespace Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open Keygen.RootPackets (Pair)
open Alias29.Images.Startup (Node nodeLo0 nodeLo1)
open LayerBudget (Before)
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

local instance (r : Row) (d : r.Word) : Decidable (r.Covers d) := by
  unfold Row.Covers
  infer_instance

variable {k : Fin 4}

def screen (w : Wire.Sig2752 k) (l : Fin 4) (x : BitVec 144) : Option (Draw.Entry l.val) :=
  match Draw.decode l.val x with
  | none => none
  | some v => if LayerFields.combined w l v < LayerCheck.radix l ∧
      (layer l.val).Covers v.word then some v else none

theorem screen_some {l : Fin 4} {w : Wire.Sig2752 k} {x : BitVec 144} {v : Draw.Entry l.val} :
    screen w l x = some v ↔ FirstPlain.Pass w l x v := by
  constructor
  · unfold screen
    cases d : Draw.decode l.val x with
    | none => simp
    | some t =>
      dsimp only
      split
      · rename_i ok
        rintro eq
        cases Option.some.inj eq
        exact ⟨d,ok.1,ok.2⟩
      · simp
  · intro pass
    rw [screen,pass.decoded]
    exact if_pos ⟨pass.small,pass.cover⟩

theorem screen_none {l : Fin 4} {w : Wire.Sig2752 k} {x : BitVec 144}
    (bad : screen w l x = none) : ∃ pc i c, FirstPlain.Reject w l x pc i c := by
  rcases FirstPlain.cases w l x with ⟨v,pass⟩ | reject
  · rw [screen_some.mpr pass] at bad
    contradiction
  · exact reject

structure Children where
  lf : Word
  tree : Word
  leaf : Node
  sibling : Node

def children (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (v : Draw.Entry l.val) : Children :=
  ⟨BitVec.ofNat 64 (DrawEntry.leaf a l),DrawEntry.tree a l,
    (LayerBudget.node h a w l v).extractLsb' 0 128,
    BitVec.ofNat 128 (LayerFields.combined w l v)⟩

variable {a : Accepted} {w : Wire.Sig2752 (profileIndex a)} {l : Fin 4} {p : Pair}
  {h : Hash} {s t u y : MachineState} {v : Draw.Entry l.val}
  {kg sg : Image} {input : ShrincsGolf.Input size .verify}

/-- Retain the identity of the two input nodes across the draw. -/
theorem enter (d : Before (initialState (submission kg sg image) .verify input)
    input.2.1 a w l s) (r : Order.PairAt s p) : DrawEntry.Entry s a l p := by
  obtain ⟨_,e⟩ := d.entry rfl
  exact ⟨e.data,⟨⟨r.toNodes,e.draw.data,e.draw.bound⟩,e.draw.pc,e.draw.index,e.draw.ptr⟩⟩

/-- The draw positions select the address and leaf packet, while
the decoded quotient and remainder supply the actual sibling. -/
theorem inputs (e : DrawEntry.Entry s a l p) (fields : FixedWire.Fields s w)
    (pe : PairsEnd.Done s u y h a w l v)
    (ld : Leaf.Done s y t l
      (evalWithAnswerFn h (Leaf.packet s w l (PairsEnd.endpoints h a w l v)).run)) :
    let c := children h a w l v
    TreeHead.Inputs t c.lf c.tree c.leaf c.sibling := by
  obtain ⟨tr,lf,small⟩ := e.data.address l
  have same : Leaf.packet s w l (PairsEnd.endpoints h a w l v) =
      LayerBudget.packet h a w l v := by
    rw [Leaf.packet,tr,lf]
    rfl
  rw [same] at ld
  rw [lf] at small
  refine TreeHead.Inputs.of_words ?_ (ld.tree.trans tr) ?_ ?_ ?_
  · change t.getReg .x26 = BitVec.ofNat 64 (DrawEntry.leaf a l)
    rw [ld.leaf,← lf,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [ld.high,ld.low]
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 64) (start₁ := 0) (len₁ := 64) rfl]
    rfl
  · rw [ld.saved.2.2,ld.saved.2.1,pe.atLeaf.hi,pe.atLeaf.lo,LayerFields.sibling fields]
    unfold nodeLo1 nodeLo0
    rw [BitVec.extractLsb'_append_extractLsb']
    rfl
  · change (BitVec.ofNat 64 (DrawEntry.leaf a l)).toNat < 4096
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact small

#print axioms screen_some
#print axioms screen_none
#print axioms enter
#print axioms inputs
end Reference
end Alias29.U2752.Verifier
