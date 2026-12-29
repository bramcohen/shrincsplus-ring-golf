import SignLogHT3BatchDone2752

/-!
The tip phase of the second pass, frames 823 down to 412 (docs/reduction/
SignLogHT3WalkReturnPlan2752.md, "Descent design"). The first-pass `Heap` is kept against a
snapshot `q`, re-taken after each finished tip, so every first-pass store lemma applies.

* `Snap b r M f c st cur q s` : at the seek of frame `f` in mode one; frames above `f` are
  finished (`Done`, all `cap` records), frames up to `f` keep OUT = USED and STOP.
* `Snap.insert` : a tip insertion at `f` keeps `Snap` with the count one higher.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

structure Snap (b : Word) (r : MachineState) (M : Nat → Nat) (f : Nat) (c st : Nat → Nat)
    (cur : Nat → Word) (q s : MachineState) : Prop where
  pc : s.pc = b
  mode : s.getReg .x7 = 1
  ptr : s.getReg .x4 = frame f
  lo : 411 ≤ f
  hi : f < 824
  heap : Heap q s c st cur
  shape : Shape q M
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart q j + 72 * cap j ≤ listStart q k
  top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24
  above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart q j
  outW : ∀ j, 2 ≤ j → j < 824 → TopBatch.read s ((frame j).toNat + 48) = outStart q j
  fresh : ∀ j, 2 ≤ j → j ≤ f → TopBatch.read s ((frame j).toNat + 52) = outStart q j ∧
    TopBatch.read s ((frame j).toNat + 56) = outStart q j + 4 * cap j
  done : ∀ j, f < j → j < 824 → Done q s j (cap j)
  records : Records s
  ports : TopHash.Ports s
  x6 : s.getReg .x6 = frame 1
  regs : ∀ i ∈ kept, s.getReg i = r.getReg i
  start : ∀ j, 1 ≤ j → j < 824 → listStart q j = listStart r j
  link : s.getMem 0xb2000 = r.getMem 0xb2000

/-- A read survives a store that changed only the tip's frame word, the packet and its list. -/
theorem read_keep {v : MachineState} {k : Nat} (hk : k < 824)
    (keep : ∀ a, a ≠ frame k → ¬ portArea a → ¬ listArea q k a → v.getMem a = s.getMem a)
    {x : Nat} (hx : x < 2^60) (nf : x - x % 8 ≠ 0x92000 + 64 * k)
    (np : 0x2060 ≤ x - x % 8)
    (nl : x - x % 8 < listStart q k ∨ listStart q k + 32 * cap k ≤ x - x % 8) :
    TopBatch.read v x = TopBatch.read s x := by
  have an := align_nat (n := x) (by omega)
  apply read_of_word
  apply keep
  · intro e; apply nf; have := congrArg BitVec.toNat e; rw [an, frame_nat (by omega)] at this
    exact this
  · unfold portArea; rw [an]; omega
  · unfold listArea; rw [an]; omega

theorem Snap.insert (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (h : Snap b r M f c st cur q s) (lo : 412 ≤ f) (room : c f < cap f) (hash : Hash) :
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c f + 93 ∧
      Snap b r M f (Function.update c f (c f + 1)) st cur q v := by
  obtain ⟨v, o, seg, ho, vpc, vx4, hv, rv, vregs, keep⟩ :=
    tip_insert_one seek tips twins h.heap h.shape h.records h.ports h.pc h.ptr h.x6 h.mode lo
      h.hi room hash
  have hf := h.hi
  have fN := frame_nat (j := f) (by omega)
  have lf := h.above f (by omega) hf
  have rd (x : Nat) (hx : x < 2^60) (nf : x - x % 8 ≠ 0x92000 + 64 * f) (np : 0x2060 ≤ x - x % 8)
      (nl : x - x % 8 < listStart q f ∨ listStart q f + 32 * cap f ≤ x - x % 8) :=
    read_keep (s := s) hf keep hx nf np nl
  have frameRead (j : Nat) (hj : j < 824) (d : Nat) (hd : 8 ≤ d) (hd2 : d < 64) :
      TopBatch.read v ((frame j).toNat + d) = TopBatch.read s ((frame j).toNat + d) := by
    rw [frame_nat (by omega)]
    apply rd _ (by omega) (by omega) (by omega) (.inl (by omega))
  have n7 : Reg.x7 ∉ storeScratch := by decide
  have n6 : Reg.x6 ∉ storeScratch := by decide
  refine ⟨v, o, seg, ho, ⟨vpc, (vregs .x7 n7).trans h.mode, vx4, h.lo, hf, hv, h.shape, h.apart,
    h.top, h.above, ?_, ?_, ?_, rv, ?_, (vregs .x6 n6).trans h.x6, ?_, h.start, ?_⟩⟩
  · intro j j2 hj; rw [frameRead j hj 48 (by decide) (by decide)]; exact h.outW j j2 hj
  · intro j j2 hj
    have hj' : j < 824 := by omega
    rw [frameRead j hj' 52 (by decide) (by decide), frameRead j hj' 56 (by decide) (by decide)]
    exact h.fresh j j2 hj
  · intro j fj hj
    apply (h.done j fj hj).transport
    intro x hx
    have lj := h.above j (by omega) hj
    have ap := h.apart f j (by omega) fj hj
    have tj := h.top j (by omega) hj
    have aj := h.shape.listAlign j (by omega) hj
    have jN := frame_nat (j := j) (by omega)
    rcases hx with rfl | rfl | ⟨x1, x2⟩
    · exact frameRead j hj 44 (by decide) (by decide)
    · exact frameRead j hj 52 (by decide) (by decide)
    · unfold outStart at x1 x2
      apply rd _ (by omega) (by omega) (by omega) (.inr (by omega))
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.ports
    exact ⟨(vregs .x5 (by decide)).trans a1, (vregs .x10 (by decide)).trans a2,
      (vregs .x11 (by decide)).trans a3, (vregs .x12 (by decide)).trans a4,
      (vregs .x27 (by decide)).trans a5⟩
  · intro i hi; rw [vregs i (kept_store hi)]; exact h.regs i hi
  · rw [← h.link]
    apply keep
    · intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this
      simp at this; omega
    · unfold portArea; simp
    · unfold listArea; simp; omega

#print axioms Snap.insert

end Alias29.U2752.SignerLog.HT3Walk
