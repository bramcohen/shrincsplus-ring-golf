import Top2752ScanTipWalk

/-!
# Entering a recovery join with complete prefixes

`RecoverAt.join` takes both finished children from the processed suffix and the parent
from the pending prefix. The wide-loop input uses all the physical child entries but
only the two prefixes up to COMPLETE for its draws. `runB_children` identifies the exact
`moreB` program in `batchNode` on this split.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.HT3.Frames (capacity)
set_option autoImplicit false

def batchChildren (H : Heap) (j : Nat) : Ch :=
  let L := H (2 * j)
  let R := H (2 * j + 1)
  ⟨L.es.take L.done, R.es.take R.done, L.es.drop L.done, R.es.drop R.done,
    if 412 ≤ 2 * j then tipLR else joinLR (2 * j),
    if 412 ≤ 2 * j + 1 then tipLR else joinLR (2 * j + 1),
    if 412 ≤ 2 * j then 5 else 2 * capacity (2 * j),
    if 412 ≤ 2 * j + 1 then 5 else 2 * capacity (2 * j + 1)⟩

theorem runB_children (H : Heap) (j f : Nat) :
    runB j (batchChildren H j) f =
      moreB j (capAt j) (H (2 * j)).es (H (2 * j + 1)).es
        ((H (2 * j)).es.take (H (2 * j)).done)
        ((H (2 * j + 1)).es.take (H (2 * j + 1)).done) f := by
  simp only [runB, batchChildren, List.take_append_drop]

theorem RecoverAt.join {T : Leaves} {A H : Heap} {m : MachineState} {j : Nat}
    (h : RecoverAt T A m H j) (lo : 2 ≤ j) (hi : j < 412) :
    let K := batchChildren H j
    HeldW T j K m (H j).es ∧ CursorB m j K.X K.Y (H j).s (H j).q ∧
    (H j).s ≤ K.X.length + K.Y.length ∧
    K.X.length = (H (2 * j)).done ∧ K.Y.length = (H (2 * j + 1)).done := by
  have left := h.finished (2 * j) (by omega) (by omega)
  have right := h.finished (2 * j + 1) (by omega) (by omega)
  obtain ⟨node, cursor, bound⟩ := h.descending.join lo hi
  have ld := le_min_iff.mp left.bound
  have rd := le_min_iff.mp right.bound
  have lx : (batchChildren H j).X.length = (H (2 * j)).done := by
    simp only [batchChildren, List.length_take, min_eq_left ld.2]
  have ly : (batchChildren H j).Y.length = (H (2 * j + 1)).done := by
    simp only [batchChildren, List.length_take, min_eq_left rd.2]
  refine ⟨⟨h.env, node, ?_, ?_, ?_, ?_, left.kid.cap, right.kid.cap, ?_, ?_⟩,
    cursor, ?_, lx, ly⟩
  · simp only [batchChildren, List.take_append_drop]
    exact left.kid.node
  · simp only [batchChildren, List.take_append_drop]
    exact right.kid.node
  · rw [lx]; exact left.complete
  · rw [ly]; exact right.complete
  · rw [lx]; exact ld.1
  · rw [ly]; exact rd.1
  · rw [lx, ly]; exact bound

#print axioms runB_children
#print axioms RecoverAt.join

end Alias29.U2752.Top.Mem
