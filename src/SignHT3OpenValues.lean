import SignHT3HeapRoute
import SignTopTokens

/-! Read the ideal opening from the two chosen subtrees. The first
sibling determines the carry and the opposite root determines the
saved quotient and token. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 route tipOf bitsBelow route_top)
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {s : MachineState} {S : OpenScan} {t : Top2752 S.toScan} {p : Place} {o : Opened}

private theorem Label.child {i : ℕ} {x : Node} (h : Label s i x) :
    TopTokens.child (s.getMem (ptr i)) (s.getMem (ptr i + 8)) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [TopTokens.child, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem (ptr i)).isLt, Nat.shiftLeft_eq, Nat.add_comm]
  exact h.read

theorem Copied.pair (heap : Copied s (S.chosen t.out)) :
    TopTokens.pair s = S.pair t.out := by
  rw [S.pair_chosen]
  exact Prod.ext heap.left.label.child heap.right.label.child

/-- Path facts about a successful opening. The two top children are
indexed by the actual pair selected by the scan. -/
structure Linked (s : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (p : Place) (o : Opened) : Prop where
  found : open3 S t p = some o
  index : o.index = p.2.2.2.val
  leaf : o.leaf = t.leaves.getD p.2.2.2.val []
  path : Path s p.2.2.2.val (top p.2.2.2.val) (o.siblings, o.nonce)
  other : o.other = if p.2.2.2.val < 256 then (S.pair t.out).2 else (S.pair t.out).1
  root : Label s (sibling p.2.2.2.val (top p.2.2.2.val)) o.other

theorem Copied.opened (heap : Copied s (S.chosen t.out)) (p : Place) :
    ∃ o, Linked s S t p o := by
  let r := p.2.2.2.val
  have hr : r < 412 := p.2.2.2.isLt
  let c := S.chosen t.out
  let v := if r < 256 then c.1 else c.2
  let w := if r < 256 then c.2 else c.1
  have chosen : Placed s (node r (top r)) v := by
    rw [root_index hr]
    unfold v
    split
    · exact heap.left
    · exact heap.right
  have peer : Label s (sibling r (top r)) w.val := by
    have hs : HT3.left r (top r) = 2 := by
      have := node_split r (top r)
      rw [root_index hr] at this
      split at this <;> omega
    rw [sibling, hs, root_index hr]
    unfold w
    split
    · exact heap.right.label
    · exact heap.left.label
  have plan : route r = (!decide (r < 256), trail r (top r)) :=
    Prod.ext (route_top r hr) (by rw [route_eq hr])
  let path := v.path (trail r (top r))
  refine ⟨⟨r, t.leaves.getD r [], path.1, path.2, w.val⟩,
    ?_, rfl, rfl, chosen.path hr le_rfl, ?_, peer⟩
  · unfold open3
    rw [if_pos hr, plan]
    by_cases side : r < 256 <;> simp [path, v, w, side, c] <;> exact ⟨rfl, rfl⟩
  · rw [S.pair_chosen]
    change w.val = if r < 256 then c.2.val else c.1.val
    unfold w
    split <;> rfl

/-- The opened marks refer to an actual retained row. Cached tops
supply both hypotheses through Top.cached_leaves. -/
theorem Linked.leaf_at (h : Linked s S t p o) (size : t.leaves.length = 412)
    (shape : Top.Shaped t.leaves) :
    t.leaves[o.index]? = some o.leaf ∧ o.leaf.length = 22 ∧
      ∀ c < 22, (o.leaf.getD c []).length = Top.width c ∧ Top.Small (o.leaf.getD c []) := by
  have valid : p.2.2.2.val < t.leaves.length := by rw [size]; exact p.2.2.2.isLt
  rw [h.index, h.leaf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valid,
    Option.getD_some]
  exact ⟨rfl, shape _ (List.getElem_mem _)⟩

theorem Linked.head (h : Linked s S t p o) :
    o.siblings.head? = some (o.siblings.headD 0) ∧
    Label s (sibling p.2.2.2.val 0) (o.siblings.headD 0) := by
  have pos : 0 < top p.2.2.2.val := by unfold top; split <;> decide
  have length : o.siblings.length = top p.2.2.2.val := h.path.length
  constructor
  · cases eq : o.siblings with
    | nil => rw [eq, List.length_nil] at length; omega
    | cons => rfl
  · rw [List.headD_eq_getD]
    exact h.path.read 0 pos

theorem Linked.label (h : Linked s S t p o) :
    label s p.2.2.2.val = (o.siblings.headD 0).toNat := h.head.2.read

theorem Linked.mark (h : Linked s S t p o) :
    Top.markFor (S.pair t.out) p.2.2.2.val = Top.token o.other := by
  rw [Top.markFor, h.other]

theorem Linked.token (h : Linked s S t p o) (saved : TopTokens.Stored s (S.pair t.out)) :
    (s.getMem (if p.2.2.2.val < 256 then 5000 else 4992)).toNat = Top.token o.other := by
  rw [h.other]
  split
  · exact saved.right
  · exact saved.left

theorem Linked.quotient (h : Linked s S t p o) (saved : TopTokens.Stored s (S.pair t.out)) :
    let offset := opposite p.2.2.2.val (top p.2.2.2.val)
    value (s.getMem (5008 + offset)) (s.getMem (5016 + offset)) = Top.quotient o.other := by
  dsimp only [opposite]
  rw [root_index p.2.2.2.isLt, h.other]
  split
  · exact saved.rightQuotient
  · exact saved.leftQuotient

end Alias29.U2752.Signer.Scan.HT3.Opening
