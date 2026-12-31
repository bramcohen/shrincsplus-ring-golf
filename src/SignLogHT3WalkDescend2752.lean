import TopSeekDescend
import SignLogHT3WalkRecords2752

/-!
Descents of the HT3 first pass in any image holding the seek code, in frame-index form
(docs/reduction/HT3FirstPassWalk2752.md, event 2).

* `frame_nat`, `child_frame` : `frame j` is `0x92000 + 64j`, and LEFT plus the draw offset of
  STEP `i` is `frame (2j + i % 2)`.
* `descend_join` : at seek on a nonroot join with room, LEFT = `frame (2j)` and CUR = 0, 18 steps
  reach seek on child `2j + STEP % 2`.
* `descend_root` : the same at the root in 13 steps.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span Kept)

variable {im : Image} {b : Word} {s : MachineState} {j : Nat} {i : Word}

theorem frame_nat (hj : j < 2^40) : (frame j).toNat = 0x92000 + 64*j := by
  unfold frame; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem offset_nat (i : Word) : (TopSeek.offset i).toNat = 64 * (i.toNat % 2) := by
  unfold TopSeek.offset TopSeek.side
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and]
  have one : (1 : Word).toNat = 1 := rfl
  rw [one, Nat.and_one_is_mod, Nat.shiftLeft_eq]
  have : i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem child_frame (hj : j < 2^30) (i : Word) :
    frame (2*j) + TopSeek.offset i = frame (2*j + i.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  have two : i.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_add, offset_nat, frame_nat (by omega), frame_nat (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; ring

theorem descend_join (c : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (mode : s.getReg .x7 = 0)
    (hj : j < 2^30) (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) (step : word s (frame j) 24 = i)
    (cursor : word s (frame j) 28 = 0) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = b ∧ t.getReg .x4 = frame (2*j + i.toNat % 2) ∧ Kept s t := by
  have ne : frame (2*j) ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this; simp at this
  obtain ⟨t, run, tpc, x4, keep⟩ :=
    TopSeek.descend_child c pc ptr nr mode span space left ne step cursor
  exact ⟨t, run, tpc, x4.trans (child_frame hj i), keep⟩

theorem descend_root (c : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame 1) (ref : s.getReg .x6 = frame 1) (mode : s.getReg .x7 = 0)
    (span : Span (frame 1) 64)
    (left : word s (frame 1) 16 = frame 2) (step : word s (frame 1) 24 = i)
    (cursor : word s (frame 1) 28 = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = b ∧ t.getReg .x4 = frame (2 + i.toNat % 2) ∧ Kept s t := by
  have rootTest : TopSeek.root s = true := by rw [TopSeek.root, ptr, ref]; simp
  obtain ⟨u, visit, here, frm, keep⟩ := TopSeek.seek c pc (ptr.symm ▸ span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootTest, if_true] at visit here
  have same (k : Nat) : TopSeek.field u k = word s (frame 1) k := by
    rw [TopSeek.field, frm, ptr, word, word, MachineState.getMem, MachineState.getMem, keep.mem]
  obtain ⟨t, run, next, out⟩ := TopSeek.join c here (by rw [frm, ptr]; exact span)
  have empty : TopSeek.live u = false := by rw [TopSeek.live, same, cursor]; rfl
  have lazy : TopSeek.batch u = false := by rw [TopSeek.batch, keep.regs _ (by decide), mode]; rfl
  have target := out.frame
  simp only [TopSeek.joinCost, TopSeek.joinPC, empty, lazy, Bool.false_eq_true, Bool.false_or,
    if_false] at run next target
  rw [TopSeek.draw, same, same, left, step] at target
  rw [TopSeek.loc, Nat.mul_zero, BitVec.add_zero] at next
  exact ⟨t, visit.trans run, next, target.trans (child_frame (j := 1) (by decide) i),
    keep.trans out.toKept⟩

#print axioms offset_nat
#print axioms child_frame
#print axioms descend_join
#print axioms descend_root

end Alias29.U2752.SignerLog.HT3Walk
