import Top2752RootFirst
import Top2752ScanUseLay
import TopBatchSearch2752

/-!
# Reading both usable lists at the recovery root

The root has no output array. Its LEFT word points to the adjacent frames
2 and 3. Their OUT and USED fields give the two half-open ranges used by
`combine_root`. Each pointer names the record of the corresponding usable
entry, so comparing the label words implements `agree 1`.
-/

namespace Alias29.U2752.Top.Mem.RootSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Frames (addr lists)
open TopBatch (prepared w)
set_option autoImplicit false

variable {s : MachineState} {H : Heap} {lx ly lr : Nat → Ent → Nat × Nat}
  {cx cy c j : Nat} {es : List Ent} {U : List Nat}

structure Layout (s : MachineState) (H : Heap) : Prop where
  children : TopBatch.Children s (H 2).use.length (H 3).use.length
  aligned : Aligned (prepared s) H
  left : ∀ i, i < (H 2).use.length →
    TopCombine.ptr (prepared s) (TopCombine.lp (prepared s) i) = slotAt 2 ((H 2).use.getD i 0)
  right : ∀ i, i < (H 3).use.length →
    TopCombine.ptr (prepared s) (TopCombine.rp (prepared s) i) = slotAt 3 ((H 3).use.getD i 0)

private theorem prepared_read (s : MachineState) (p : Word) :
    TopCombine.read (prepared s) p = TopCombine.read s p := rfl

private theorem pointer (hj : j = 2 ∨ j = 3) (kid : Kid s j es lr c U)
    (i : Nat) (hi : i < U.length) :
    TopCombine.ptr (prepared s) (TopCombine.addr (w (outAt j)) i) = slotAt j (U.getD i 0) := by
  have row := kid_row (P := 1) (by decide) hj kid i hi
  have pos : TopCombine.addr (w (outAt j)) i + 0 = w (outAt j + 4*i) :=
    (BitVec.add_zero _).trans (bv_ofNat_add _ _)
  rw [TopCombine.ptr, pos, prepared_read, TopBatch.word_read, row.1,
    List.getD_eq_getElem _ _ hi]
  rfl

private theorem range (hj : j = 2 ∨ j = 3) (kid : Kid s j es lr c U) :
    TopCombine.Range (prepared s) (w (outAt j)) (w (outAt j + 4 * U.length)) U.length := by
  obtain ⟨-, al, -, bd, -⟩ := out_facts j (by omega)
  have size := kid.size
  have start := TopBatch.small (by omega : outAt j ≤ 2^24)
  have stop := TopBatch.small (by omega : outAt j + 4 * U.length ≤ 2^24)
  constructor
  · rw [TopCombine.span, start]
    exact ⟨al, by unfold MEMORY_BYTES; omega⟩
  · rw [stop, start]
  · intro i hi
    obtain ⟨-, -, ok, room, top⟩ := kid_row (P := 1) (by decide) hj kid i hi
    have num : (slotAt j U[i]).toNat = ptrP j U[i] :=
      TopBatch.small (n := ptrP j U[i]) (by omega)
    rw [pointer hj kid i hi, List.getD_eq_getElem _ _ hi, TopCombine.span, num]
    exact ⟨ok, by unfold MEMORY_BYTES; omega⟩

private theorem label (hj : j = 2 ∨ j = 3) (kid : Kid s j es lr c U)
    (i : Nat) (hi : i < U.length) :
    TopCombine.read (prepared s) (slotAt j U[i] + 24) =
      w (half s (slotAt j U[i] + 24) 0) := by
  obtain ⟨-, -, -, room, top⟩ := kid_row (P := 1) (by decide) hj kid i hi
  have al := (out_facts j (by omega)).1
  unfold ptrP at room
  conv_lhs =>
    rw [prepared_read, show slotAt j U[i] + 24 = w (ptrP j U[i] + 24) from bv_ofNat_add _ _,
      TopBatch.word_read,
      show ptrP j U[i] + 24 = (lists j).toNat + 32 * U[i] + 24 + 4 * 0 by unfold ptrP; omega,
      read_rec s (by omega) al (by decide) rfl 0 (by decide)]
  rfl

theorem layout (frame : s.getReg .x4 = addr 1) (st : Static s 1)
    (kl : Kid s 2 (H 2).es lx cx (H 2).use) (kr : Kid s 3 (H 3).es ly cy (H 3).use) :
    Layout s H := by
  have child : TopCombine.child s = addr 2 := by
    rw [TopCombine.child, frame]
    change TopCombine.read s (w (0x92000 + 64 * 1 + 16)) = _
    rw [TopBatch.word_read, frame_read s (j := 1) (off := 16) (by decide) (by decide)
      rfl 0 (by decide) rfl, st.left]
    rfl
  have kids : (prepared s).getReg .x28 = addr 2 := child
  have l : (prepared s).getReg .x29 = w (outAt 2) := by
    change TopCombine.read s (TopCombine.child s + 48) = _
    rw [child]
    change TopCombine.read s (w (0x92000 + 64 * 2 + 48)) = _
    rw [TopBatch.word_read, frame_read s (j := 2) (off := 48) (by decide) (by decide)
      rfl 0 (by decide) rfl, kl.out]
  have le : (prepared s).getReg .x30 = w (outAt 2 + 4 * (H 2).use.length) := by
    change TopCombine.read s (TopCombine.child s + 52) = _
    rw [child]
    change TopCombine.read s (w (0x92000 + 64 * 2 + 52)) = _
    rw [TopBatch.word_read, frame_read s (j := 2) (off := 48) (by decide) (by decide)
      rfl 1 (by decide) rfl, kl.used]
  have r : TopCombine.rightStart (prepared s) = w (outAt 3) := by
    rw [TopCombine.rightStart, kids, prepared_read]
    change TopCombine.read s (w (0x92000 + 64 * 3 + 48)) = _
    rw [TopBatch.word_read, frame_read s (j := 3) (off := 48) (by decide) (by decide)
      rfl 0 (by decide) rfl, kr.out]
  have re : TopCombine.rightEnd (prepared s) = w (outAt 3 + 4 * (H 3).use.length) := by
    rw [TopCombine.rightEnd, kids, prepared_read]
    change TopCombine.read s (w (0x92000 + 64 * 3 + 52)) = _
    rw [TopBatch.word_read, frame_read s (j := 3) (off := 48) (by decide) (by decide)
      rfl 1 (by decide) rfl, kr.used]
  have left (i : Nat) (hi : i < (H 2).use.length) :
      TopCombine.ptr (prepared s) (TopCombine.lp (prepared s) i) =
        slotAt 2 ((H 2).use.getD i 0) := by
    rw [TopCombine.lp, l, pointer (.inl rfl) kl i hi]
  have right (j : Nat) (hj : j < (H 3).use.length) :
      TopCombine.ptr (prepared s) (TopCombine.rp (prepared s) j) =
        slotAt 3 ((H 3).use.getD j 0) := by
    rw [TopCombine.rp, r, pointer (.inr rfl) kr j hj]
  refine ⟨⟨by rw [frame, TopCombine.span]; decide,
    ⟨by rw [kids, TopCombine.span]; decide, ?_, ?_⟩⟩, ?_, left, right⟩
  · rw [l, le]
    exact range (.inl rfl) kl
  · rw [r, re]
    exact range (.inr rfl) kr
  · intro i j hi hj
    have li := kl.idx _ (List.getElem_mem hi)
    have rj := kr.idx _ (List.getElem_mem hj)
    have a := (kl.node.slots _ li).label
    have b := (kr.node.slots _ rj).label
    rw [TopCombine.Match, left i hi, right j hj, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hj, label (.inl rfl) kl i hi, label (.inr rfl) kr j hj,
      agree, atE, atE, List.getD_eq_getElem _ _ li, List.getD_eq_getElem _ _ rj, beq_iff_eq]
    constructor
    · intro eq
      have := ofNat_half_inj eq
      rw [a, b] at this
      exact this
    · intro eq
      rw [a, b]
      exact congrArg w eq

#print axioms layout

end Alias29.U2752.Top.Mem.RootSearch
