import SignLogCapChildRowModel2752
import SignLogOwnerNumber2752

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

structure Index (h : Height) (j k x : Nat) : Prop where
  lo : 2 ≤ j
  hi : j < 2*h.count
  levels : k+j.log2 = h.value.toNat
  offset : j = 2^j.log2+x

theorem locate (lo : 2 ≤ j) (hi : j < 2*h.count) :
    Index h j (h.value.toNat-j.log2) (j-2^j.log2) := by
  have left := Nat.log2_self_le (by omega : j ≠ 0)
  have depth : j.log2 ≤ h.value.toNat := by
    by_contra! bad
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show h.value.toNat+1 ≤ j.log2 by omega)
    rw [pow_succ] at bound
    unfold Height.count at hi
    omega
  exact ⟨lo,hi,by omega,by omega⟩

theorem Index.bound (r : Index h j k x) : k ≤ 5 ∧ siteBlock k (x+1) ≤ 256 := by
  have pos : j ≠ 0 := by have := r.lo; omega
  have right := ((Nat.log2_eq_iff pos).mp rfl).2
  rw [pow_succ] at right
  have height : h.value.toNat ≤ 6 := by cases h <;> decide
  have lo := r.lo
  have off := r.offset
  have levels := r.levels
  have depth : 0 < j.log2 := by
    by_contra! zero
    rw [show j.log2 = 0 by omega,pow_zero] at right
    omega
  refine ⟨by omega,?_⟩
  unfold siteBlock
  calc
    _ ≤ 2^j.log2 * 2^(k+2) := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(j.log2+(k+2)) := (pow_add _ _ _).symm
    _ ≤ 2^8 := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 256 := rfl

theorem Index.next (r : Index h j (k+1) x) (b : Nat) (hb : b ≤ 1) :
    Index h (2*j+b) k (2*x+b) := by
  have lo := r.lo
  have pos : j ≠ 0 := by omega
  have left := Nat.log2_self_le pos
  have right := ((Nat.log2_eq_iff pos).mp rfl).2
  have next : (2*j+b).log2 = j.log2+1 := by
    rw [Nat.log2_eq_iff (by omega),pow_succ,pow_succ,pow_succ]
    rw [pow_succ] at right
    constructor <;> omega
  have levels := r.levels
  have off := r.offset
  have lt : j < h.count := lt_of_lt_of_le right
    (Nat.pow_le_pow_right (by decide) (by omega : j.log2+1 ≤ h.value.toNat))
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [next]; omega
  · rw [next,pow_succ]; omega

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
