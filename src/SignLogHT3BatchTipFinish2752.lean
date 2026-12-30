import SignLogHT3BatchEntry2752
import SignLogHT3BatchTipEvent2752
import TopBatchTips2752

/-!
A full tip frame in the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Descent design", step 2 for a tip). The seek of a full tip reaches the batch entry
`loc 159` in 4 steps; `TopBatch.finish_tip` then completes the list, writes the filtered
output and moves to the seek of the next frame in mode one.

* `Outs r` : the installer's output words: OUT = USED = `listStart + 64·cap`,
  STOP = OUT + `4·cap`, and the 72-byte-per-record footprint below `2^24`.
* `read_frame` : the batch word reader at a frame equals the seek word reader.
* `finish_full_tip` : at the seek of a full nonroot tip in mode one, `4 + tipCost` steps reach
  `FinishedTip`, with the next frame not the root.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Kept)

variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

/-- The output start of frame `j`. -/
def outStart (r : MachineState) (j : Nat) : Nat := listStart r j + 64 * cap j

/-- The installer's output words and the widened footprint. -/
structure Outs (r : MachineState) : Prop where
  out : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 48) = outStart r j
  used : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 52) = outStart r j
  stop : ∀ j, 2 ≤ j → j < 824 → TopBatch.read r ((frame j).toNat + 56) = outStart r j + 4 * cap j
  apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart r j + 72 * cap j ≤ listStart r k
  top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24

theorem frame_aligned {j : Nat} (hj : j < 824) : (frame j).toNat % 8 = 0 := by
  rw [frame_nat (by omega)]; omega

theorem read_frame (s : MachineState) {j : Nat} (hj : j < 824) (off : Nat) (ho : off < 64) :
    TopBatch.read s ((frame j).toNat + off) = (TopSeek.word s (frame j) off).toNat := by
  rw [TopSeek.word_eq_getWord32 (frame_aligned hj), toNat_zext32]
  unfold TopBatch.read
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, frame_nat (by omega)]
  have : 0x92000 + 64 * j + off < 2^64 := by omega
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt this]

theorem read_start (s : MachineState) {j : Nat} (hj : j < 824) :
    TopBatch.read s (frame j).toNat = listStart s j := by
  have := read_frame s hj 0 (by decide)
  rw [Nat.add_zero] at this
  rw [this, word_lo s _ 0 rfl rfl, lo32, BitVec.add_zero, toNat_zext32]; rfl

theorem read_end (s : MachineState) {j : Nat} (hj : j < 824) :
    TopBatch.read s ((frame j).toNat + 4) = listEnd s j := by
  rw [read_frame s hj 4 (by decide), word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32]
  rfl

theorem frame_w {j : Nat} (hj : j < 824) : frame j = TopBatch.w (frame j).toNat := by
  rw [frame_nat (by omega)]; rfl

/-- The `Tip` facts of `finish_tip` at a full tip frame. -/
theorem tip_facts {k : Nat} (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k)
    (lo : 412 ≤ k) (hk : k < 824) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) :
    TopBatch.Tip s (frame k).toNat (listStart r k) (c k) (outStart r k) := by
  have fk := frame_nat (j := k) (by omega)
  have al := shape.listAlign k (by omega) hk
  have llo := shape.listLo k (by omega) hk
  have ltop := top k (by omega) hk
  have bnd := heap.bound k (by omega) hk
  refine ⟨⟨by rw [ptr, ← frame_w hk], by omega, by omega⟩, ?_, by omega, ?_, ?_, ?_, outEq,
    by omega, by unfold outStart; omega, by omega, by unfold outStart; omega,
    by unfold outStart; have : cap k = 5 := by unfold cap; split_ifs <;> omega
       omega⟩
  · rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  · rw [read_frame s hk 16 (by decide), word_lo s _ 16 rfl rfl,
      lo32, heap.static shape (by omega) hk 16 (by decide) (by decide) (by decide) (by decide)]
    have := shape.left k (by omega) hk
    rw [if_neg (by omega)] at this
    have e : lo32 r (frame k + 16#64) = 0 := this
    unfold lo32 at e; rw [e]; rfl
  · rw [read_start s hk, heap.start k (by omega) hk]
  · rw [read_end s hk, heap.finish k (by omega) hk]


/-- The seek of a full nonroot frame reaches the batch entry in 4 steps (any mode). -/
theorem seek_full_any (code : CodeAt im b TopSeek.code) (heap : Heap r s c st cur)
    (shape : Shape r M) {k : Nat} (lo : 2 ≤ k) (hk : k < 824) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame k) (x6 : s.getReg .x6 = frame 1) (full : c k = cap k) :
    ∃ t, Steps im s 4 4 t ∧ Kept s t ∧ t.pc = loc b 159 ∧ t.getReg .x4 = frame k := by
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, ptr, x6]; simpa using frame_ne_one lo hk
  have endN : (TopSeek.word s (frame k) 4).toNat = listStart r k + 32 * c k := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← heap.finish k lo hk]; rfl
  have limN : (TopSeek.word s (frame k) 8).toNat = listStart r k + 32 * cap k := by
    rw [word_lo s _ 8 rfl rfl, lo32,
      heap.static shape (by omega) hk 8 (by decide) (by decide) (by decide) (by decide)]
    exact shape.limit k lo hk
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [endN, limN, full]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code pc (ptr.symm ▸ frame_span hk)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, run, keep, tpc, by rw [x4, ptr]⟩

/-- A full nonroot tip in mode one: seek, then `finish_tip`. -/
theorem finish_full_tip (code : CodeAt im b TopSeek.code)
    (batch : CodeAt im (loc b 159) TopBatch.code)
    (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24) {k : Nat}
    (lo : 412 ≤ k) (hk : k < 824) (pc : s.pc = b) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) (x7 : s.getReg .x7 = 1) (full : c k = cap k)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k) :
    ∃ t u n, Steps im s (4 + n) (4 + n) u ∧ Kept s t ∧
      n = TopBatch.tipCost t (frame k).toNat (listStart r k) (c k) ∧
      TopBatch.FinishedTip (loc b 159) t u (frame k).toNat (listStart r k) (c k) (outStart r k) := by
  obtain ⟨t, run, keep, tpc, tx4⟩ := seek_full_any code heap shape (by omega) hk pc ptr x6 full
  have g (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, keep.mem]
  have ht := heap.congr keep.mem
  have tx6 : t.getReg .x6 = frame 1 := (keep.regs .x6 (by decide)).trans x6
  have tx7 : t.getReg .x7 = 1 := (keep.regs .x7 (by decide)).trans x7
  have tout : TopBatch.read t ((frame k).toNat + 48) = outStart r k := by
    unfold TopBatch.read MachineState.getWord32 at outEq ⊢
    simpa only [g] using outEq
  have tip := tip_facts ht shape top tout lo hk tx4 tx6
  obtain ⟨u, run2, fin⟩ := TopBatch.finish_tip batch tpc (by rw [tx7]; decide) tip
  exact ⟨t, u, _, run.trans run2, keep, rfl, fin⟩

#print axioms read_frame
#print axioms finish_full_tip
#print axioms tip_facts

end Alias29.U2752.SignerLog.HT3Walk
