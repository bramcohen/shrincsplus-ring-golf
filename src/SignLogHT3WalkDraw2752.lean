import SignLogHT3WalkScan2752
import TopSeekRows

/-!
One lazy draw of a join in any image holding the seek code
(docs/reduction/HT3FirstPassWalk2752.md, event 4).

* `draw_scan` : at loc 24 in lazy mode (x7 = 0), the range code, the draw label and the partner
  scan loop reach either loc 51 (exhausted) or loc 43 (the first partner with the drawn label).
  The drawn record is `TopSeek.current s` and the partner range ends at `TopSeek.limit s`. The
  scan starts at `x16`: the partner list's START on a fresh draw, the saved CUR on re-entry.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc label Span Kept)

variable {im : Image} {b : Word} {s : MachineState}

theorem draw_scan (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24) (mode : s.getReg .x7 = 0)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (valid : Span (TopSeek.current s) 32) (m : Nat)
    (lim : (TopSeek.limit s).toNat = (s.getReg .x16).toNat + 32*m)
    (slots : ∀ i, i < m → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) :
    ∃ t k, Steps im s (10 + k) (10 + k) t ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      ((t.pc = loc b 51 ∧ k = 4*m+1) ∨
        (t.pc = loc b 43 ∧ ∃ i, i < m ∧ k = 4*(i+1) ∧
          t.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) ∧
          label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  have lazy : TopSeek.batch s = false := by rw [TopSeek.batch, mode]; rfl
  obtain ⟨a, run1, apc, rng⟩ := TopSeek.range c pc p d
  simp only [TopSeek.rowCost, TopSeek.rowPC, lazy, Bool.false_and, Bool.false_eq_true,
    if_false] at run1 apc
  have stop : a.getReg .x22 = TopSeek.limit s := by
    rw [rng.stop, TopSeek.clipped, lazy]; rfl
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
  refine ⟨t, k, ?_, rng.toKept.trans (keep2.trans cur.toKept), ?_, ?_, ?_, ?_, ?_⟩
  · have := (run1.trans run2).trans run3
    rwa [show 9 + 1 + k = 10 + k by omega] at this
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

#print axioms draw_scan

end Alias29.U2752.SignerLog.HT3Walk
