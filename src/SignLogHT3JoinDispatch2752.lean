import SignLogHT3WalkLiveEvent2752
import SignLogHT3WalkDraw2752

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
  obtain ⟨a, t, visit, keep, same, run, next, kp, fx4, x9, x8, x13, x14, _⟩ :=
    join_dispatch_raw code pc ptr nr hj span space left
  have liveF : TopSeek.live a = false := by rw [TopSeek.live, same, cursor]; rfl
  have batchT : TopSeek.batch a = true := by
    rw [TopSeek.batch, keep.regs .x7 (by decide)]; exact bne_iff_ne.mpr mode
  simp only [TopSeek.joinCost, TopSeek.joinPC, liveF, batchT, Bool.false_eq_true, if_false,
    if_true] at run next
  exact ⟨t, visit.trans run, next, kp, fx4 (by simp [batchT]), x9, x8, x13, x14⟩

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
  have rc : TopSeek.rowCost s ≤ 14 := by
    simp only [TopSeek.rowCost, bt, small, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  obtain ⟨t, k, run, kp, rest⟩ := draw_scan_of c pc p d
    (by simp only [TopSeek.rowPC, bt, small, Bool.true_and, Bool.false_eq_true, if_false])
    valid m lim slots
  exact ⟨t, k, run, kp, rc, rest⟩

#print axioms fresh_dispatch
#print axioms draw_long
#print axioms draw_scan_one
end Alias29.U2752.SignerLog.HT3Walk
