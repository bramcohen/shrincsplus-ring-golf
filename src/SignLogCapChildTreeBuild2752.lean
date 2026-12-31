import SignLogCapChildTreeLevels2752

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

def layer (h : Height) : Nat → Shape
  | 0 => tipShape (halves h) (tips h)
  | k+1 =>
    let d := h.value.toNat-(k+1)
    .join (bits h d) (prior d) (limit d) (layer h k)

def make (h : Height) : ∀ k : Nat, ∀ {Q : Type} (e : Subtree k ↪ Q),
    Built e (layer h k) labelDec
  | 0,_,e => (tip (halves h) (tips h)).build e
  | k+1,_,e =>
    let d := h.value.toNat-(k+1)
    let K : Kit RowLabel (layer h k) labelDec := ⟨Subtree k,make h k⟩
    (Uniform2752.GiveUp.LogRows.Orders.OwnerModel.branch K (bits h d) (bits_le h d) (prior d) (limit d) (prior_le d)).build e

theorem make_zero (h : Height) (e : Subtree 0 ↪ Q) :
    (make h 0 e).tree.newCap = tips h := (make h 0 e).fits.cap

theorem make_next (h : Height) (k : Nat) (e : Subtree (k+1) ↪ Q) :
    let d := h.value.toNat-(k+1)
    let L := (make h k (lhs (lhs e))).tree
    let R := (make h k (rhs (lhs e))).tree
    ∃ (dis : Disjoint L.region R.region)
      (away : Disjoint (L.region ∪ R.region) (Set.range (rhs e))),
      (make h (k+1) e).tree =
        TreeModel.joinNode (compareLow (bits h d)) (prior d) (limit d) (prior_le d)
          L R dis (rhs e) away labelDec label_low := by
  intro d L R
  have a := (make h k (lhs (lhs e))).inside
  have b := (make h k (rhs (lhs e))).inside
  refine ⟨separate (lhs e) a b,separate e (includeBoth (lhs e) a b) Set.Subset.rfl,?_⟩
  rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
