import Top2752ScanUseLay

/-! Between the output array of a frame and the next list, the
allocator reserves a second array of the same size. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.HT3.Frames (capacity lists advance stop w)
set_option autoImplicit false

/-- The two consecutive advances past OUT each add four bytes per
output pointer. The frame bounds keep both additions within a word. -/
theorem next_list_eq {i : Nat} (hi : i < 824) :
    (lists (i + 1)).toNat = outAt i + 8 * capacity i := by
  have bound := (out_facts i hi).2.2.2.1
  have stride : (w (capacity i) <<< (2 : Nat)).toNat = 4 * capacity i := by
    rw [BitVec.toNat_shiftLeft, w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, show (2 : Nat)^2 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have finish : (stop i (lists i)).toNat = outAt i + 4 * capacity i := by
    rw [stop, BitVec.toNat_add, stride]
    exact Nat.mod_eq_of_lt (by unfold outAt at bound; omega)
  rw [lists, advance, BitVec.toNat_add, finish, stride, Nat.mod_eq_of_lt (by omega)]
  omega

theorem out_before_lists {i j : Nat} (lt : i < j) (hi : j < 824) :
    outAt i + 8 * capacity i ≤ (lists j).toNat := by
  rw [← next_list_eq (show i < 824 by omega)]
  rcases (show i + 1 ≤ j by omega).eq_or_lt with eq | step
  · rw [eq]
  have := lists_mono step hi
  omega

#print axioms next_list_eq
#print axioms out_before_lists
end Alias29.U2752.Top.Mem
