import SignLogCapChildTreeBuild2752
import SignLogCapChildTreePorts2752

/-! See docs/reduction/SignLogCapChildFixedTree2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {h : Height} {i j k x : Nat} {Q : Type}

variable {load : Inputs} {e : Atom ↪ Q}

def Index.port (r : Index h j k x) (load : Inputs) (e : Atom ↪ Q) : Subtree k ↪ Q :=
  (subtreeAt load k x r.bound.1 r.bound.2).run.trans e

def Index.node (r : Index h j k x) (load : Inputs) (e : Atom ↪ Q) :=
  (make h k (r.port load e)).tree

def heap (h : Height) (load : Inputs) (e : Atom ↪ Q) (j : Nat) : TreeModel Q RowLabel :=
  if ok : 2 ≤ j ∧ j < 2*h.count then (locate ok.1 ok.2).node load e
  else (locate (h := h) (j := 2) (by decide) (by cases h <;> decide)).node load e

theorem Index.lookup (r : Index h j k x) :
    heap h load e j = r.node load e := by
  have levels := r.levels
  have off := r.offset
  have a : k = h.value.toNat-j.log2 := by omega
  have b : x = j-2^j.log2 := by omega
  subst k x
  rw [heap,dif_pos ⟨r.lo,r.hi⟩]

theorem Index.left (r : Index h j (k+1) x) :
    lhs (lhs (r.port load e)) = (r.next 0 (by decide)).port load e := by
  have a := expandLeft load r.bound.1 r.bound.2 (r.next 0 (by decide)).bound.2
  exact congrArg (fun q => Function.Embedding.trans q e) a

theorem Index.right (r : Index h j (k+1) x) :
    rhs (lhs (r.port load e)) = (r.next 1 (by decide)).port load e := by
  have a := expandRight load r.bound.1 r.bound.2 (r.next 1 (by decide)).bound.2
  exact congrArg (fun q => Function.Embedding.trans q e) a

theorem Index.slot (r : Index h j (k+1) x) : x < 32 := by
  have hi := r.bound.2
  have m : 8 ≤ (2:Nat)^(k+1+2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k+1+2)
  have := Nat.mul_le_mul_left (x+1) m
  unfold siteBlock at hi
  omega

theorem Index.packet (r : Index h j (k+1) x) (p : RowLabel × RowLabel) :
    rhs (r.port load e) p =
      e (.merge ⟨k,by have := r.bound.1; omega⟩ ⟨x,r.slot⟩ p.1 p.2) :=
  congrArg e (expandMerge load r.bound.1 r.bound.2 r.slot p)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
