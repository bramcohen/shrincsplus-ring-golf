import TopSeekPartner
import TopSeekRows

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open TopSeek (loc label Cursor Span)
variable {im : Image} {base : Word}

theorem scan_loop (c : CodeAt im base TopSeek.code) (m : Nat) :
    ∀ s : MachineState, s.pc = loc base 39 →
      (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*m →
      (∀ i, i < m → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) →
      ∃ t k, Steps im s k k t ∧ Cursor s t ∧
        ((t.pc = loc base 51 ∧ k = 4*m+1) ∨
          (t.pc = loc base 43 ∧ ∃ i, i < m ∧ k = 4*(i+1) ∧
            t.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) ∧
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = s.getReg .x21 ∧
            ∀ i', i' < i → label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ s.getReg .x21)) := by
  induction m with
  | zero =>
    intro s pc lim _
    have stop : TopSeek.past s = true := by
      simp only [TopSeek.past, BitVec.ult, Nat.mul_zero, Nat.add_zero] at lim ⊢
      rw [lim]; simp
    obtain ⟨t, run, tpc, cur⟩ := TopSeek.exhaust c pc stop
    exact ⟨t, 1, run, cur, .inl ⟨tpc, rfl⟩⟩
  | succ m ih =>
    intro s pc lim valid
    have v0 := valid 0 (by omega)
    rw [Nat.mul_zero, BitVec.add_zero] at v0
    have more : (s.getReg .x16).ult (s.getReg .x22) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; omega
    obtain ⟨u, run, upc, cur, x16u⟩ := TopSeek.compare c pc more v0
    have mu : u.mem = s.mem := cur.mem
    have g (p : Word) : u.getMem p = s.getMem p := by simp only [MachineState.getMem, mu]
    have lab (p : Word) : label u p = label s p := by
      simp only [label, TopSeek.word, g]
    have hi : (s.getReg .x16).toNat + 32*(m+1) < 2^64 := by
      have := (s.getReg .x22).isLt; omega
    have step32 : (s.getReg .x16 + 32).toNat = (s.getReg .x16).toNat + 32 := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have shift (i : Nat) : s.getReg .x16 + 32 + BitVec.ofNat 64 (32*i) =
        s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    by_cases same : (s.getReg .x21 != label s (s.getReg .x16)) = true
    · rw [if_pos same] at upc
      have lim' : (u.getReg .x22).toNat = (u.getReg .x16).toNat + 32*m := by
        rw [cur.limit, x16u, step32]; omega
      have valid' : ∀ i, i < m → Span (u.getReg .x16 + BitVec.ofNat 64 (32*i)) 32 := by
        intro i hi; rw [x16u, shift]; exact valid (i+1) (by omega)
      obtain ⟨t, k, run2, cur2, out⟩ := ih u upc lim' valid'
      refine ⟨t, 4+k, run.trans run2, cur.trans cur2, ?_⟩
      have x21u : u.getReg .x21 = s.getReg .x21 := cur.key
      rcases out with ⟨tpc, rfl⟩ | ⟨tpc, i, hi', rfl, x16t, labi, first⟩
      · exact .inl ⟨tpc, by ring⟩
      · refine .inr ⟨tpc, i+1, by omega, by ring, ?_, ?_, ?_⟩
        · rw [x16t, x16u, shift]
        · rw [x16u, shift, lab, x21u] at labi; exact labi
        · intro i' h
          cases i' with
          | zero =>
            simp only [Nat.mul_zero, BitVec.add_zero]
            simp only [bne_iff_ne, ne_eq] at same
            exact fun e => same e.symm
          | succ i'' =>
            have f := first i'' (by omega)
            rw [x16u, shift, lab, x21u] at f; exact f
    · rw [if_neg same] at upc
      refine ⟨u, 4, run, cur, .inr ⟨upc, 0, by omega, rfl, ?_, ?_, ?_⟩⟩
      · rw [x16u]; rfl
      · simp only [Nat.mul_zero, BitVec.add_zero]
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at same
        exact same.symm
      · intro i' h; omega
end
section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {s : MachineState}

theorem draw_scan_of (c : CodeAt im b TopSeek.code) (pc : s.pc = loc b 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (rpc : TopSeek.rowPC s = 38)
    (valid : Span (TopSeek.current s) 32) (m : Nat)
    (lim : (TopSeek.clipped s).toNat = (s.getReg .x16).toNat + 32*m)
    (slots : ∀ i, i < m → Span (s.getReg .x16 + BitVec.ofNat 64 (32*i)) 32) :
    ∃ t k, Steps im s (TopSeek.rowCost s + 1 + k) (TopSeek.rowCost s + 1 + k) t ∧ Kept s t ∧
      t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      ((t.pc = loc b 51 ∧ k = 4*m+1) ∨
        (t.pc = loc b 43 ∧ ∃ i, i < m ∧ k = 4*(i+1) ∧
          t.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)) ∧
          label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  obtain ⟨a, run1, apc, rng⟩ := TopSeek.range c pc p d
  rw [rpc] at apc
  obtain ⟨u, run2, upc, keep2, x4u, x13u, x14u, x16u, x20u, x21u, x22u⟩ :=
    TopSeek.scan c apc (by rw [rng.drawPtr]; exact valid)
  have mem : u.mem = s.mem := keep2.mem.trans rng.mem
  have lab (q : Word) : label u q = label s q := by
    simp only [label, TopSeek.word, MachineState.getMem, mem]
  have lab1 (q : Word) : label a q = label s q := by
    simp only [label, TopSeek.word, MachineState.getMem, rng.mem]
  have x16 : u.getReg .x16 = s.getReg .x16 := x16u.trans rng.cursor
  obtain ⟨t, k, run3, cur, out⟩ := scan_loop c m u upc
    (by rw [x22u, rng.stop, x16]; exact lim) (by rw [x16]; exact slots)
  have x21 : u.getReg .x21 = label s (TopSeek.current s) := by rw [x21u, lab1, rng.drawPtr]
  refine ⟨t, k, (run1.trans run2).trans run3, rng.toKept.trans (keep2.trans cur.toKept),
    by rw [cur.frame, x4u, rng.frame], by rw [cur.step, x13u, rng.step],
    by rw [cur.side, x14u, rng.side], by rw [cur.draw, x20u, rng.drawPtr], ?_⟩
  rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16t, li, first⟩
  · exact .inl ⟨tpc, hk⟩
  · refine .inr ⟨tpc, i, hi, hk, by rw [x16t, x16], by rw [← x21, ← lab, ← x16]; exact li,
      fun i' h => ?_⟩
    have f := first i' h; rwa [x21, lab, x16] at f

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
  obtain ⟨t, k, run, rest⟩ := draw_scan_of c pc p d
    (by simp only [TopSeek.rowPC, lazy, Bool.false_and, Bool.false_eq_true, if_false])
    valid m (by rw [TopSeek.clipped, lazy]; exact lim) slots
  have rc : TopSeek.rowCost s + 1 + k = 10 + k := by
    simp only [TopSeek.rowCost, lazy, Bool.false_eq_true, if_false]; omega
  exact ⟨t, k, rc ▸ run, rest⟩
end
#print axioms draw_scan
end Alias29.U2752.SignerLog.HT3Walk
