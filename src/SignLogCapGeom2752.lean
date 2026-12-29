import SignLogHeapFrames2752
import SignRouteOfferFrame

/-! See docs/reduction/SignLogCapSearch2752.md. Where the record lists of
the capped search lie: frame j owns 72 bytes per record of capacity from
its list start, the lists follow one another from 0xc0000, and all of them
end below 2^24 and below the caller's scratch at 0xff6000. Generic in the
layer. -/
namespace Alias29.U2752.LogCap.Geom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (w)
open LogHeap (lists capacity limit output stop advance)
set_option autoImplicit false

/-- The list start of frame j as a number. -/
def listNat (l : Layer) : Nat → Nat
  | 0 => 0xc0000
  | j+1 => listNat l j + 72 * capacity l j

theorem listNat_bound (l : Layer) : listNat l 1984 + 72 * 11800 ≤ 2^24 := by
  cases l <;> decide +kernel

theorem listNat_mono (l : Layer) {i j : Nat} (h : i ≤ j) : listNat l i ≤ listNat l j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Lists of different frames do not overlap. -/
theorem listNat_gap (l : Layer) {i j : Nat} (h : i < j) :
    listNat l i + 72 * capacity l i ≤ listNat l j :=
  listNat_mono l h

theorem listNat_low (l : Layer) (j : Nat) : 0xc0000 ≤ listNat l j :=
  listNat_mono l (Nat.zero_le j)

/-- The end of every list a frame below 1984 owns. -/
theorem listNat_high (l : Layer) {j : Nat} (hj : j < 1984) :
    listNat l j + 72 * capacity l j + 72 * 11800 ≤ 2^24 :=
  have m := listNat_mono l (show j+1 ≤ 1984 from hj)
  have b := listNat_bound l
  by rw [listNat] at m; omega

theorem lists_nat (l : Layer) : ∀ j, j ≤ 1984 → (lists l j).toNat = listNat l j
  | 0, _ => rfl
  | j+1, hj => by
    have ih := lists_nat l j (by omega)
    have b := listNat_bound l
    have m := listNat_mono l (show j+1 ≤ 1984 from hj)
    rw [listNat] at m
    rw [lists, advance, stop, output, limit, listNat]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ih]
    omega

/-- Record i of frame j, for i up to the capacity. -/
theorem slot_nat (l : Layer) {j i : Nat} (hj : j < 1984) (hi : i ≤ capacity l j) :
    (lists l j + w (32 * i)).toNat = listNat l j + 32 * i := by
  have h := listNat_high l hj
  rw [BitVec.toNat_add, lists_nat l j (by omega), BitVec.toNat_ofNat]
  omega

theorem limit_nat (l : Layer) {j : Nat} (hj : j < 1984) :
    (limit l j (lists l j)).toNat = listNat l j + 32 * capacity l j := by
  have h := listNat_high l hj
  rw [limit, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    lists_nat l j (by omega)]
  omega

/-- A record word is no scratch cell of the caller. -/
theorem not_safe (l : Layer) {j : Nat} (hj : j < 1984) {x : Word}
    (lo : listNat l j ≤ x.toNat) (hi : x.toNat < listNat l j + 72 * capacity l j) :
    ¬ Signer.Scan.Attached.Route.LowerCall.Safe x := by
  have h := listNat_high l hj
  have low := listNat_low l j
  intro hs
  rcases hs with ⟨a, _⟩ | ⟨a, b⟩ | ⟨a, b⟩ | a <;> omega

#print axioms listNat_bound
#print axioms lists_nat
#print axioms slot_nat
#print axioms limit_nat
#print axioms not_safe

end Alias29.U2752.LogCap.Geom
