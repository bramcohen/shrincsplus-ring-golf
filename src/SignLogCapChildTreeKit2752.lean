import SignLogCapChildTreeLeaves2752

/-! See docs/reduction/SignLogCapChildFixedTree2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {h : Height} {i j k x : Nat} {Q : Type}

def repack (h : Height) (k : Nat) : Kit RowLabel (layer h k) labelDec :=
  ⟨Subtree k,make h k⟩

theorem repackZero (h : Height) : repack h 0 = tip (halves h) (tips h) := rfl

theorem repackSucc (h : Height) (k : Nat) :
    let d := h.value.toNat-(k+1)
    repack h (k+1) = Uniform2752.GiveUp.LogRows.Orders.OwnerModel.branch (repack h k)
      (bits h d) (bits_le h d) (prior d) (limit d) (prior_le d) := by
  rfl

theorem fullFour : repack .four 3 = ownerKit 16 := by
  rw [repackSucc,repackSucc,repackSucc,repackZero]
  rfl

theorem fullFive : repack .five 4 = ownerKit 32 := by
  rw [repackSucc,repackSucc,repackSucc,repackSucc,repackZero]
  rfl

theorem fullSix : repack .six 5 = ownerKit 64 := by
  rw [repackSucc,repackSucc,repackSucc,repackSucc,repackSucc,repackZero]
  rfl

theorem sameBuild {s : Shape} {a b : Kit RowLabel s labelDec} (eq : a = b)
    (p : a.Port ↪ Q) (q : b.Port ↪ Q) (same : HEq p q) :
    (a.build p).tree = (b.build q).tree := by
  subst b
  rw [eq_of_heq same]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
