import TopSeekPartner

/-!
The partner scan loop of the HT3 seek code in any image holding it
(docs/reduction/HT3FirstPassWalk2752.md, event 4).

* `scan_loop` : at loc 39 with `x22 = x16 + 32m` and the `m` slots readable, the loop reaches
  either loc 51 (exhausted) after `4m + 1` steps, or loc 43 at the first slot `i` whose label is
  `x21`, after `4(i+1)` steps with `x16 = old x16 + 32(i+1)`. All registers the loop does not use
  and all memory are kept (`Cursor`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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
#print axioms scan_loop

end Alias29.U2752.SignerLog.HT3Walk
