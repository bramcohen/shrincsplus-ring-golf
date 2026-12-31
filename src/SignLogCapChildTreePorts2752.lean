import SignLogCapChildTreeIndex2752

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

variable {A : Type} {a b c d r : Nat}

theorem shiftStart (eq : a = b) (n : Named A a c r) :
    (Eq.mp (congrArg (fun i => Named A i c r) eq) n).run = n.run := by
  subst b
  rfl

theorem shiftLength (eq : c = d) (n : Named A a c r) :
    (Eq.mp (congrArg (fun i => Named A a i r) eq) n).run = n.run := by
  subst d
  rfl

theorem expandTip (load : Inputs) (hx : x < 64) (hi : siteBlock 0 (x+1) ≤ 256) :
    (subtreeAt load 0 x (by decide) hi).run = (tipAt load x hx).run := by
  rw [subtreeAt]
  exact (shiftStart (Nat.mul_comm x 4).symm (tipAt load x hx))

theorem expandLeft (load : Inputs) (lim : k+1 ≤ 5)
    (hi : siteBlock (k+1) (x+1) ≤ 256) (le : siteBlock k (2*x+1) ≤ 256) :
    lhs (lhs (subtreeAt load (k+1) x lim hi).run) =
      (subtreeAt load k (2*x) (by omega) le).run := by
  rw [subtreeAt,shiftLength (block_sum k)]
  exact shiftStart (block_left k x) (subtreeAt load k (2*x) (by omega) le)

theorem expandRight (load : Inputs) (lim : k+1 ≤ 5)
    (hi : siteBlock (k+1) (x+1) ≤ 256) (le : siteBlock k (2*x+1+1) ≤ 256) :
    rhs (lhs (subtreeAt load (k+1) x lim hi).run) =
      (subtreeAt load k (2*x+1) (by omega) le).run := by
  rw [subtreeAt,shiftLength (block_sum k)]
  exact shiftStart (block_right k x) (subtreeAt load k (2*x+1) (by omega) le)

theorem expandMerge (load : Inputs) (lim : k+1 ≤ 5)
    (hi : siteBlock (k+1) (x+1) ≤ 256) (hx : x < 32) (p : RowLabel × RowLabel) :
    rhs (subtreeAt load (k+1) x lim hi).run p =
      Atom.merge ⟨k,by omega⟩ ⟨x,hx⟩ p.1 p.2 := by
  rw [subtreeAt,shiftLength (block_sum k)]
  rfl

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
