import SignLogHT3WalkLiveEvent2752
import SignLogHT3WalkDraw2752

/-!
The mode-one draw path at a join (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design", events 1 and 2). Heap-free control flow.

* `fresh_dispatch` : the seek of a nonroot join that has room, no saved cursor and mode one
  reaches `batch_draw` (`loc 55`) in 16 steps, with the children in x8/x9 by the STEP bit.
* `draw_long` : at `loc 24` in mode one, a draw past the drawn child's COMPLETE goes to
  advance (`loc 51`) in 11 steps.
* `draw_scan_one` : otherwise the range is clipped (`TopSeek.clipped`) and the partner loop runs:
  `rowCost + 1 + k` steps to advance or to `matched` (`loc 43`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept word)

variable {im : Image} {b : Word} {s : MachineState} {j : Nat}

theorem fresh_dispatch (code : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (hj : j < 2^30)
    (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) (cursor : word s (frame j) 28 = 0)
    (mode : s.getReg .x7 ≠ 0) :
    ∃ t, Steps im s 16 16 t ∧ t.pc = loc b 55 ∧ Kept s t ∧ t.getReg .x4 = frame j ∧
      t.getReg .x9 = frame (2*j + (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x8 = frame (2*j + 1 - (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x13 = word s (frame j) 24 ∧
      t.getReg .x14 = TopSeek.side (word s (frame j) 24) := by
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, ptr]; simpa using nr
  have fullF : TopSeek.full s = false := by
    unfold TopSeek.full TopSeek.field; rw [ptr, space]; rfl
  have ne : frame (2*j) ≠ 0 := by
    intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this; simp at this
  have tipF : TopSeek.tip s = false := by
    rw [TopSeek.tip, TopSeek.field, ptr, left]; simpa using ne
  obtain ⟨a, visit, here, frm, keep⟩ := TopSeek.seek code pc (ptr.symm ▸ span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullF, tipF, Bool.false_eq_true,
    if_false] at visit here
  have same (k : Nat) : TopSeek.field a k = word s (frame j) k := by
    rw [TopSeek.field, frm, ptr, word, word, MachineState.getMem, MachineState.getMem, keep.mem]
  obtain ⟨t, run, next, out⟩ := TopSeek.join code here (by rw [frm, ptr]; exact span)
  have liveF : TopSeek.live a = false := by
    rw [TopSeek.live, same, cursor]; rfl
  have batchT : TopSeek.batch a = true := by
    rw [TopSeek.batch, keep.regs .x7 (by decide)]; exact bne_iff_ne.mpr mode
  simp only [TopSeek.joinCost, TopSeek.joinPC, liveF, batchT, Bool.false_eq_true, if_false,
    if_true] at run next
  have fr := out.frame
  simp only [liveF, batchT, Bool.false_or, if_true] at fr
  refine ⟨t, visit.trans run, next, keep.trans out.toKept, by rw [fr, frm, ptr], ?_, ?_, ?_, ?_⟩
  · rw [out.drawn, TopSeek.draw, same, same, left, child_frame hj]
  · rw [out.partner, TopSeek.other, same, same, left, other_frame hj]
  · rw [out.step, same]
  · rw [out.bit, same]

theorem draw_long (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24) (mode : s.getReg .x7 ≠ 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (big : TopSeek.long s = true) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = loc b 51 ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 := by
  have bt : TopSeek.batch s = true := bne_iff_ne.mpr mode
  obtain ⟨a, run1, apc, rng⟩ := TopSeek.range c pc p d
  simp only [TopSeek.rowCost, TopSeek.rowPC, bt, big, Bool.true_and, if_true] at run1 apc
  exact ⟨a, run1, apc, rng.toKept, rng.frame, rng.step⟩

theorem draw_scan_one (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24)
    (mode : s.getReg .x7 ≠ 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) (small : TopSeek.long s = false)
    (valid : Span (TopSeek.current s) 32) (m : Nat)
    (lim : (TopSeek.clipped s).toNat = (s.getReg .x16).toNat + 32*m)
    (slots : ∀ i, i < m → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) :
    ∃ t k, Steps im s (TopSeek.rowCost s + 1 + k) (TopSeek.rowCost s + 1 + k) t ∧ Kept s t ∧
      TopSeek.rowCost s ≤ 14 ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      ((t.pc = loc b 51 ∧ k = 4*m+1) ∨
        (t.pc = loc b 43 ∧ ∃ i, i < m ∧ k = 4*(i+1) ∧
          t.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) ∧
          label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  have bt : TopSeek.batch s = true := bne_iff_ne.mpr mode
  obtain ⟨a, run1, apc, rng⟩ := TopSeek.range c pc p d
  have pc38 : TopSeek.rowPC s = 38 := by
    simp only [TopSeek.rowPC, bt, small, Bool.true_and, Bool.false_eq_true, if_false]
  have rc : TopSeek.rowCost s ≤ 14 := by
    simp only [TopSeek.rowCost, bt, small, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  rw [pc38] at apc
  have stop : a.getReg .x22 = TopSeek.clipped s := rng.stop
  obtain ⟨u, run2, upc, keep2, x4u, x13u, x14u, x16u, x20u, x21u, x22u⟩ :=
    TopSeek.scan c apc (by rw [rng.drawPtr]; exact valid)
  have mem : u.mem = s.mem := keep2.mem.trans rng.mem
  have lab (q : Word) : label u q = label s q := by
    simp only [label, TopSeek.word, MachineState.getMem, mem]
  have lab1 (q : Word) : label a q = label s q := by
    simp only [label, TopSeek.word, MachineState.getMem, rng.mem]
  have x16 : u.getReg .x16 = s.getReg .x16 := x16u.trans rng.cursor
  obtain ⟨t, k, run3, cur, out⟩ := scan_loop c m u upc
    (by rw [x22u, stop, x16]; exact lim) (by rw [x16]; exact slots)
  have x21 : u.getReg .x21 = label s (TopSeek.current s) := by
    rw [x21u, lab1, rng.drawPtr]
  refine ⟨t, k, (run1.trans run2).trans run3, rng.toKept.trans (keep2.trans cur.toKept), rc,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [cur.frame, x4u, rng.frame]
  · rw [cur.step, x13u, rng.step]
  · rw [cur.side, x14u, rng.side]
  · rw [cur.draw, x20u, rng.drawPtr]
  · rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16t, li, first⟩
    · exact .inl ⟨tpc, hk⟩
    · refine .inr ⟨tpc, i, hi, hk, by rw [x16t, x16], ?_, ?_⟩
      · rw [← x21, ← lab, ← x16]; exact li
      · intro i' h
        have f := first i' h
        rw [x21, lab, x16] at f; exact f

#print axioms fresh_dispatch
#print axioms draw_long
#print axioms draw_scan_one

end Alias29.U2752.SignerLog.HT3Walk
