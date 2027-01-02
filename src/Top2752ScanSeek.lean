import Top2752ScanRep
import TopSeekDispatch

/-!
# Seek and join dispatch at a represented frame

Status: proves where the shared HT3 seek and join code goes from a frame whose state is
represented (`Mem.Rep`), with memory unchanged; not shown: the tip, matched and scan steps (later
parts).

Definitions.
* `Static m j`: the words of frame `j` that the first pass never writes, as the install leaves
  them: LIMIT = `lists j + 32·capacity j`, MOD, LEFT = frame `2j` (0 at a tip), PARENT = frame
  `j/2`, HEADER and (at a tip) TRIPLE. `static_of_fields` reads them from `Frames.Fields`.

Statements, for frame `j` with `2 ≤ j < 824`, x4 = `addr j`, x6 = `addr 1` and pc at seek:
* `seek_full`: a list of length at least its cap goes to `full` in 4 steps;
* `seek_tip`: a tip with room goes to `tip` in 6 steps;
* `seek_join`: a join with room goes to `join` in 6 steps; `seek_root`: frame 1 in 1 step.
* `join_live`: at `join`, CUR ≠ 0 goes to `have` (9 steps) with x9 the drawing child, x8 the
  partner child, x13 = STEP, x14 = STEP mod 2 and x16 = CUR;
* `join_draw`: at `join` with CUR = 0 and x7 = 0, the machine is back at seek in 12 steps with
  x4 = the frame of child `2j + STEP mod 2`.
All of them keep memory (`TopSeek.Kept`).
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (Kept field loc)
set_option autoImplicit false

variable {im : Image} {base : Word} {s : MachineState} {j : Nat}

/-! ### Frame fields as seen by the shared code -/

theorem field_half (p : s.getReg .x4 = addr j) (k : Nat) (hk : k < 16) :
    field s (4 * k) = BitVec.ofNat 64 (half s (frameAt j (k / 2 * 8)) (k % 2)) := by
  unfold field TopSeek.word half frameAt
  rw [p]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have lt := (extractWord32 (s.getMem (addr j + BitVec.ofNat 64 (k / 2 * 8))) (k % 2)).isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  interval_cases k <;> rfl

theorem span_frame (hj : j < 824) : TopSeek.Span (addr j) 64 := by
  unfold TopSeek.Span
  rw [HT3.Frames.addr_nat (by omega)]
  unfold MEMORY_BYTES
  omega

/-- The words that the first pass never writes. -/
structure Static (m : MachineState) (j : Nat) : Prop where
  limit : half m (frameAt j 8) 0 = (lists j).toNat + 32 * HT3.Frames.capacity j
  modulus : half m (frameAt j 8) 1 = HT3.Frames.modulus j
  left : half m (frameAt j 16) 0 = if j < 412 then (addr (2 * j)).toNat else 0
  parent : half m (frameAt j 16) 1 = (addr (j / 2)).toNat
  header : m.getMem (frameAt j 32) = HT3.Frames.header j (HT3.Frames.origin j) (HT3.Frames.level j)
  triple : 412 ≤ j → half m (frameAt j 40) 0 = 0x80000 + 72 * HT3.Frames.leafNo j

theorem static_congr {m m' : MachineState} {j : Nat}
    (same : ∀ off ∈ [8, 16, 32, 40], m'.getMem (frameAt j off) = m.getMem (frameAt j off))
    (h : Static m j) : Static m' j := by
  have e8 := same 8 (by simp)
  have e16 := same 16 (by simp)
  have e32 := same 32 (by simp)
  have e40 := same 40 (by simp)
  exact ⟨by rw [half, e8]; exact h.limit, by rw [half, e8]; exact h.modulus,
    by rw [half, e16]; exact h.left, by rw [half, e16]; exact h.parent, e32.trans h.header,
    fun t => by rw [half, e40]; exact h.triple t⟩

private theorem word_at {t : MachineState} (hj : j < 824) (k : Nat) (hk : k < 16) :
    t.getWord32 (addr j + BitVec.ofNat 64 (4 * k)) =
      extractWord32 (t.getMem (frameAt j (k / 2 * 8))) (k % 2) := by
  have al : (addr j).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  have w := TopSeek.word_eq_getWord32 al t (4 * k)
  unfold TopSeek.word at w
  have e := congrArg (fun x : Word => x.truncate 32) w
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq] at e
  rw [← e, frameAt]
  interval_cases k <;> rfl

private theorem limits : ∀ i, i < 824 →
    (HT3.Frames.limit i (lists i)).toNat = (lists i).toNat + 32 * HT3.Frames.capacity i ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i < 2^32 ∧
    HT3.Frames.modulus i < 2^32 ∧ (addr (2 * i)).toNat < 2^32 ∧
    (addr (i / 2)).toNat < 2^32 ∧ 0x80000 + 72 * HT3.Frames.leafNo i < 2^32 := by
  decide +kernel

theorem static_of_fields {t : MachineState} (hj : j < 824)
    (f : HT3.Frames.Fields j t) : Static t j := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := limits j hj
  have tr (x : Word) (h : x.toNat < 2^32) : (x.truncate 32).toNat = x.toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h
  have s2 := f.limit
  have s3 := f.modulus
  have s4 := f.left
  have s5 := f.parent
  rw [show (8 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, word_at hj 2 (by decide)] at s2
  rw [show (12 : Word) = BitVec.ofNat 64 (4 * 3) from rfl, word_at hj 3 (by decide)] at s3
  rw [show (16 : Word) = BitVec.ofNat 64 (4 * 4) from rfl, word_at hj 4 (by decide)] at s4
  rw [show (20 : Word) = BitVec.ofNat 64 (4 * 5) from rfl, word_at hj 5 (by decide)] at s5
  refine ⟨?_, ?_, ?_, ?_, f.header, fun h => ?_⟩
  · rw [half, s2, tr _ (by rw [l1]; exact l2), l1]
  · rw [half, s3, tr _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact l3),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [half, s4]
    split
    · exact tr _ l4
    · rfl
  · rw [half, s5, tr _ l5]
  · have s6 := f.triple h
    rw [show (40 : Word) = BitVec.ofNat 64 (4 * 10) from rfl, word_at hj 10 (by decide)] at s6
    rw [half, s6, tr _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact l6),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ### Seek -/

private theorem not_root (hj : 2 ≤ j) (hj' : j < 824) (p : s.getReg .x4 = addr j)
    (r : s.getReg .x6 = addr 1) : TopSeek.root s = false := by
  rw [TopSeek.root, p, r]
  apply beq_eq_false_iff_ne.mpr
  intro e
  have := congrArg BitVec.toNat e
  rw [HT3.Frames.addr_nat (by omega), HT3.Frames.addr_nat (by omega)] at this
  omega

private theorem full_iff (p : s.getReg .x4 = addr j) (st : Static s j) {n : Nat}
    (fin : endOf s j = (lists j).toNat + 32 * n) (small : (lists j).toNat + 32 * n < 2^32)
    (lim : (lists j).toNat + 32 * HT3.Frames.capacity j < 2^32) :
    TopSeek.full s = decide (HT3.Frames.capacity j ≤ n) := by
  have e4 := field_half p 1 (by decide)
  have e8 := field_half p 2 (by decide)
  simp only [Nat.mul_one, show 1 / 2 * 8 = 0 by rfl, show 1 % 2 = 1 by rfl,
    show 2 / 2 * 8 = 8 by rfl, show 2 % 2 = 0 by rfl] at e4 e8
  rw [TopSeek.full, e4, e8, ← endOf, fin, st.limit, BitVec.ult]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : HT3.Frames.capacity j ≤ n <;> simp [h]; omega

theorem capacity_eq (hj : 2 ≤ j) : HT3.Frames.capacity j = Uniform2752.Top.cap j := by
  rw [HT3.Frames.capacity, if_neg (by omega)]

/-- A list at its cap. -/
theorem seek_full (c : CodeAt im base TopSeek.code) (pc : s.pc = base) (hj : 2 ≤ j)
    (hj' : j < 824) (p : s.getReg .x4 = addr j) (r : s.getReg .x6 = addr 1) (st : Static s j)
    {n : Nat} (fin : endOf s j = (lists j).toNat + 32 * n)
    (small : (lists j).toNat + 32 * n < 2^32) (cap : Uniform2752.Top.cap j ≤ n) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = loc base 159 ∧ t.getReg .x4 = addr j ∧ Kept s t := by
  obtain ⟨-, l2, -⟩ := limits j hj'
  have nr := not_root hj hj' p r
  have fl := full_iff p st fin small l2
  rw [capacity_eq hj, decide_eq_true cap] at fl
  obtain ⟨t, run, tp, t4, k⟩ := TopSeek.seek c pc (by rw [p]; exact span_frame hj')
  simp only [TopSeek.seekCost, TopSeek.seekPC, nr, fl, Bool.false_eq_true, if_false, if_true] at run tp
  exact ⟨t, run, tp, t4.trans p, k⟩

private theorem room (hj : 2 ≤ j) (hj' : j < 824) (p : s.getReg .x4 = addr j)
    (r : s.getReg .x6 = addr 1) (st : Static s j) {n : Nat}
    (fin : endOf s j = (lists j).toNat + 32 * n) (lt : n < Uniform2752.Top.cap j) :
    TopSeek.root s = false ∧ TopSeek.full s = false ∧
      TopSeek.tip s = decide (412 ≤ j) := by
  obtain ⟨-, l2, -, l4, -⟩ := limits j hj'
  refine ⟨not_root hj hj' p r, ?_, ?_⟩
  · rw [full_iff p st fin (by rw [capacity_eq hj] at l2; omega) l2, capacity_eq hj]
    simp; omega
  · have e16 := field_half p 4 (by decide)
    simp only [show 4 * 4 = 16 by rfl, show 4 % 2 = 0 by rfl] at e16
    rw [TopSeek.tip, e16, st.left]
    by_cases h : j < 412
    · rw [if_pos h, decide_eq_false (by omega)]
      apply beq_eq_false_iff_ne.mpr
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), HT3.Frames.addr_nat (by omega)] at this
      simp at this
    · rw [if_neg h, decide_eq_true (by omega)]
      rfl

/-- A tip with room. -/
theorem seek_tip (c : CodeAt im base TopSeek.code) (pc : s.pc = base) (hj : 412 ≤ j)
    (hj' : j < 824) (p : s.getReg .x4 = addr j) (r : s.getReg .x6 = addr 1) (st : Static s j)
    {n : Nat} (fin : endOf s j = (lists j).toNat + 32 * n) (lt : n < 5) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 65 ∧ t.getReg .x4 = addr j ∧ Kept s t := by
  have cap : Uniform2752.Top.cap j = 5 := by rw [Uniform2752.Top.cap, if_neg (by omega)]
  obtain ⟨nr, nf, tp⟩ := room (by omega) hj' p r st fin (by rw [cap]; exact lt)
  rw [decide_eq_true hj] at tp
  obtain ⟨t, run, tpc, t4, k⟩ := TopSeek.seek c pc (by rw [p]; exact span_frame hj')
  simp only [TopSeek.seekCost, TopSeek.seekPC, nr, nf, tp, Bool.false_eq_true, if_false] at run tpc
  exact ⟨t, run, tpc, t4.trans p, k⟩

/-- A join with room. -/
theorem seek_join (c : CodeAt im base TopSeek.code) (pc : s.pc = base) (hj : 2 ≤ j)
    (hj2 : j < 412) (p : s.getReg .x4 = addr j) (r : s.getReg .x6 = addr 1) (st : Static s j)
    {n : Nat} (fin : endOf s j = (lists j).toNat + 32 * n) (lt : n < Uniform2752.Top.cap j) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 6 ∧ t.getReg .x4 = addr j ∧ Kept s t := by
  obtain ⟨nr, nf, tp⟩ := room hj (by omega) p r st fin lt
  rw [decide_eq_false (by omega)] at tp
  obtain ⟨t, run, tpc, t4, k⟩ := TopSeek.seek c pc (by rw [p]; exact span_frame (by omega))
  simp only [TopSeek.seekCost, TopSeek.seekPC, nr, nf, tp, Bool.false_eq_true, if_false] at run tpc
  exact ⟨t, run, tpc, t4.trans p, k⟩

/-- The root goes straight to join. -/
theorem seek_root (c : CodeAt im base TopSeek.code) (pc : s.pc = base)
    (p : s.getReg .x4 = addr 1) (r : s.getReg .x6 = addr 1) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = loc base 6 ∧ t.getReg .x4 = addr 1 ∧ Kept s t := by
  have rt : TopSeek.root s = true := by rw [TopSeek.root, p, r, beq_self_eq_true]
  obtain ⟨t, run, tpc, t4, k⟩ := TopSeek.seek c pc (by rw [p]; exact span_frame (by decide))
  simp only [TopSeek.seekCost, TopSeek.seekPC, rt, if_true] at run tpc
  exact ⟨t, run, tpc, t4.trans p, k⟩

/-! ### Join dispatch -/

private theorem step_cur (p : s.getReg .x4 = addr j) :
    field s 24 = BitVec.ofNat 64 (stepOf s j) ∧ field s 28 = BitVec.ofNat 64 (curOf s j) :=
  ⟨field_half p 6 (by decide), field_half p 7 (by decide)⟩

/-- A saved cursor goes to `have`. -/
theorem join_live (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 6)
    (hj : j < 824) (p : s.getReg .x4 = addr j) (cur : curOf s j ≠ 0) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = loc base 24 ∧ TopSeek.Children s t := by
  have lv : TopSeek.live s = true := by
    rw [TopSeek.live, (step_cur p).2]
    apply bne_iff_ne.mpr
    intro e
    have := congrArg BitVec.toNat e
    have lt := (extractWord32 (s.getMem (frameAt j 24)) 1).isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold curOf half at *; omega)] at this
    exact cur this
  obtain ⟨t, run, tpc, ch⟩ := TopSeek.join c pc (by rw [p]; exact span_frame hj)
  simp only [TopSeek.joinCost, TopSeek.joinPC, lv, if_true] at run tpc
  exact ⟨t, run, tpc, ch⟩

/-- A fresh lazy draw descends to the drawing child. -/
theorem join_draw (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 6)
    (hj : j < 412) (p : s.getReg .x4 = addr j) (st : Static s j) (cur : curOf s j = 0)
    (mode : s.getReg .x7 = 0) (lim : stepOf s j < 2^32) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = base ∧
      t.getReg .x4 = addr (2 * j + stepOf s j % 2) ∧ Kept s t := by
  obtain ⟨sc, cc⟩ := step_cur p
  have lv : TopSeek.live s = false := by rw [TopSeek.live, cc, cur]; rfl
  have bt : TopSeek.batch s = false := by rw [TopSeek.batch, mode]; rfl
  obtain ⟨t, run, tpc, ch⟩ := TopSeek.join c pc (by rw [p]; exact span_frame (by omega))
  simp only [TopSeek.joinCost, TopSeek.joinPC, lv, bt, Bool.false_eq_true, if_false] at run tpc
  have fr := ch.frame
  simp only [lv, bt, Bool.or_false, Bool.false_eq_true, if_false] at fr
  refine ⟨t, run, by rw [tpc, loc, Nat.mul_zero, BitVec.add_zero], ?_, ch.toKept⟩
  rw [fr, TopSeek.draw, sc]
  have e16 := field_half p 4 (by decide)
  simp only [show 4 * 4 = 16 by rfl, show 4 % 2 = 0 by rfl] at e16
  rw [e16, st.left, if_pos hj]
  obtain ⟨-, -, -, l4, -⟩ := limits j (by omega)
  have hs : stepOf s j % 2 < 2 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [HT3.Frames.addr_nat (j := 2 * j + stepOf s j % 2) (by omega)]
  have a2 := HT3.Frames.addr_nat (j := 2 * j) (by omega)
  have bit : ((BitVec.ofNat 64 (stepOf s j) &&& 1) <<< (6 : Nat)).toNat = 64 * (stepOf s j % 2) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat,
      show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : stepOf s j < 2^64)]
    rw [show (2 : Nat)^6 = 64 by rfl, Nat.mod_eq_of_lt (by omega)]
    ring
  rw [TopSeek.offset, TopSeek.side, BitVec.toNat_add, bit, BitVec.toNat_ofNat, a2]
  omega

end Alias29.U2752.Top.Mem
