import SignLogCapChildTreeHeap2752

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

open Lazy (sameTag)

variable {load : Inputs} {e : Atom ↪ Q} {g : Hash} {pos : Word} {z : Q → Ans}

/-- Agreement on the named merge corresponding to a heap index. -/
def Merges (h : Height) (e : Atom ↪ Q) (g : Hash) (pos : Word) (z : Q → Ans) :=
  ∀ j k x (r : Index h j (k+1) x) (p : RowLabel × RowLabel),
    labelDec (z (e (.merge ⟨k,by have := r.bound.1; omega⟩ ⟨x,r.slot⟩ p.1 p.2))) =
      joinValue g (joinHeader h.value.toNat j.log2 j) pos p

theorem Index.join [DecidableEq Q] (r : Index h j (k+1) x)
    (agree : Merges h e g pos z) :
    JoinAt h g pos (heap h load e) z j := by
  have depth := r.levels
  have hi : j < h.count := by
    have lo := r.lo
    have right := ((Nat.log2_eq_iff (by omega : j ≠ 0)).mp rfl).2
    exact lt_of_lt_of_le right (Nat.pow_le_pow_right (by decide)
      (by omega : j.log2+1 ≤ h.value.toNat))
  have ⟨cap,tag⟩ := layout r.lo hi
  have a := r.next 0 (by decide)
  have b := r.next 1 (by decide)
  obtain ⟨dis,away,eq⟩ := make_next h k (r.port load e)
  have L : heap h load e (2*j) = (make h k (lhs (lhs (r.port load e)))).tree := by
    rw [r.left]
    exact a.lookup
  have R : heap h load e (2*j+1) = (make h k (rhs (lhs (r.port load e)))).tree := by
    rw [r.right]
    exact b.lookup
  unfold JoinAt
  rw [L,R,r.lookup,cap,tag]
  refine ⟨prior j.log2,prior_le _,dis,rhs (r.port load e),away,labelDec,label_low,?_,?_⟩
  · rw [show h.value.toNat-(k+1) = j.log2 by omega] at eq
    exact eq
  · intro p
    rw [r.packet]
    exact agree j k x r p

theorem inner [DecidableEq Q] (agree : Merges h e g pos z)
    (lo : 2 ≤ j) (hi : j < h.count) : JoinAt h g pos (heap h load e) z j := by
  have a := Nat.log2_self_le (by omega : j ≠ 0)
  have depth : j.log2 < h.value.toNat := by
    by_contra! no
    exact (not_le_of_gt hi) (le_trans (Nat.pow_le_pow_right (by decide) no) a)
  have idx : Index h j (h.value.toNat-j.log2-1+1) (j-2^j.log2) := by
    rw [show h.value.toNat-j.log2-1+1 = h.value.toNat-j.log2 by omega]
    exact locate lo (by omega)
  exact idx.join agree

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
