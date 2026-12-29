import Top2752ScanTips
import TopBatchTips2752

/-!
# Recovery at a tip: the end of the list

Status: proves the step from `full` at a complete tip in recovery mode to the next frame's seek;
not shown: where the OUT word comes from (`out` is taken as given here), and the joins.

Definitions. `outAt i`: the address of frame `i`'s pointer list (`HT3.Frames.output`).
`loneB es (List.range 5)`: the indices of the entries whose value occurs once (`Top2752Recovery`).

Statement (`tip_end`). At tip `j` (`412 ≤ j < 824`), with pc at `full` (`loc b 300`), x4 = frame `j`,
x6 = frame 1, x7 = 1, `Static s j`, the OUT word of frame `j` equal to `outAt j`, and
`Node s j es tipLR 5` with five entries, the machine runs at most 86 steps. It ends at seek
(`loc b 141`) with x4 = frame `j - 1` and x7 = 1. COMPLETE of frame `j` is the list end, USED is
`outAt j + 4·|lone|`, and the pointer list at `outAt j` holds the slot addresses of the lone entries
in order. Every other dword is kept except the frame's COMPLETE/USED dwords and the 20 bytes of
the pointer list. `tip_end_layout` additionally preserves OUT, the low half of the
word containing USED.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word}

theorem out_facts : ∀ i, i < 824 → (lists i).toNat % 8 = 0 ∧ outAt i % 4 = 0 ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ outAt i ∧
    outAt i + 4 * HT3.Frames.capacity i ≤ 2^24 ∧ 0xc0000 ≤ (lists i).toNat := by
  decide +kernel

theorem word_k (m : MachineState) (q : Word) (al : q.toNat % 8 = 0) (k : Nat) (hk : k < 2) :
    m.getWord32 (q + BitVec.ofNat 64 (4 * k)) = extractWord32 (m.getMem q) k := by
  have wq := TopSeek.word_eq_getWord32 al m (4 * k)
  unfold TopSeek.word at wq
  have e := congrArg (fun x : Word => x.truncate 32) wq
  simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq] at e
  have a0 : alignToDword (BitVec.ofNat 64 (4 * k)) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2^64)]
    show _ = 0; omega
  have b0 : byteOffset (BitVec.ofNat 64 (4 * k)) / 4 = k := by
    rw [byteOffset_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2^64)]; omega
  rw [← e, a0, b0]
  exact congrArg (fun x => extractWord32 (m.getMem x) k) (BitVec.add_zero q)

theorem read_word (m : MachineState) {p : Nat} (al : p % 8 = 0) (hp : p < 2^64) (k : Nat)
    (hk : k < 2) : TopBatch.read m (p + 4 * k) = half m (BitVec.ofNat 64 p) k := by
  have al' : (BitVec.ofNat 64 p).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]; exact al
  unfold TopBatch.read half
  dsimp only [TopBatch.w]
  rw [BitVec.ofNat_add, word_k m _ al' k hk]

theorem frame_w {j off : Nat} (hj : j < 824) (ho : off < 64) :
    frameAt j off = BitVec.ofNat 64 (0x92000 + 64 * j + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [frame_nat hj ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem read_frame (m : MachineState) {j off : Nat} (hj : j < 824) (ho : off < 64)
    (al : off % 8 = 0) (k : Nat) (hk : k < 2) :
    TopBatch.read m (0x92000 + 64 * j + off + 4 * k) = half m (frameAt j off) k := by
  rw [frame_w hj ho]; exact read_word m (by omega) (by omega) k hk

theorem read_slot {m : MachineState} {j : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
    {c : Nat} (node : Node m j es lr c) (i : Nat) (hi : i < es.length)
    (hc : (lists j).toNat + 32 * es.length < 2^64) (al : (lists j).toNat % 8 = 0) :
    TopBatch.read m ((lists j).toNat + 32 * i + 28) = flag (es.map Ent.v) es[i].v := by
  have e : slotAt j i + 24 = BitVec.ofNat 64 ((lists j).toNat + 32 * i + 24) := by
    show slotAt j i + BitVec.ofNat 64 24 = _
    apply BitVec.eq_of_toNat_eq
    simp only [slotAt, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [show (lists j).toNat + 32 * i + 28 = ((lists j).toNat + 32 * i + 24) + 4 * 1 by omega,
    read_word m (by omega) (by omega) 1 (by omega), ← e]
  exact (node.slots i hi).twin

theorem lone_iff (es : List Ent) (i : Nat) (hi : i < es.length) :
    flag (es.map Ent.v) es[i].v = 0 ↔
      ((es.map Ent.v).count (es.getD i default).v == 1) = true := by
  rw [List.getD_eq_getElem _ _ hi]
  have pos : 0 < (es.map Ent.v).count es[i].v :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  unfold flag
  rw [beq_iff_eq]
  split <;> constructor <;> intro h <;> omega

theorem survivors_tips {s : MachineState} {es : List Ent} {a : Nat}
    (flags : ∀ i (h : i < es.length), TopBatch.read s (a + 32 * i + 28) = flag (es.map Ent.v) es[i].v) :
    ∀ n k, k + n ≤ es.length →
      TopBatch.survivors ((TopBatch.tips (a + 32 * k) n).map fun ptr => (ptr, TopBatch.read s (ptr + 28))) =
        ((List.range' k n).filter fun i => (es.map Ent.v).count (es.getD i default).v == 1).map
          fun i => a + 32 * i
  | 0, k, _ => by simp [TopBatch.tips, TopBatch.survivors]
  | n + 1, k, h => by
    simp only [TopBatch.tips, List.map_cons, List.range'_succ, List.filter_cons]
    rw [TopBatch.survivors, show a + 32 * k + 32 = a + 32 * (k + 1) by omega,
      survivors_tips flags n (k + 1) (by omega), flags k (by omega)]
    by_cases hl : ((es.map Ent.v).count (es.getD k default).v == 1) = true
    · rw [if_pos ((lone_iff es k (by omega)).mpr hl), if_pos hl, List.map_cons]
    · rw [if_neg (fun e => hl ((lone_iff es k (by omega)).mp e)), if_neg hl]

theorem survivors_lone {s : MachineState} {es : List Ent} {a : Nat} (len : es.length = 5)
    (flags : ∀ i (h : i < es.length), TopBatch.read s (a + 32 * i + 28) = flag (es.map Ent.v) es[i].v) :
    TopBatch.survivors (TopBatch.tipItems s a 5) = (loneB es (List.range 5)).map fun i => a + 32 * i := by
  have h := survivors_tips flags 5 0 (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at h
  rw [TopBatch.tipItems, h, loneB, List.range_eq_range']

theorem seek_pc (b : Word) : TopBatch.seek (TopCombine.loc b 300) = TopCombine.loc b 141 := by
  rw [TopBatch.seek, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (b + ·) (by decide)

theorem tip_end_layout (c : HT3.Matched.Blocks im b) {s : MachineState} {j : Nat} {es : List Ent}
    (hj : 412 ≤ j) (hj' : j < 824) (pc : s.pc = TopCombine.loc b 300)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) (p7 : s.getReg .x7 = 1)
    (st : Static s j) (out : half s (frameAt j 48) 0 = outAt j)
    (node : Node s j es tipLR 5) (len : es.length = 5) :
    ∃ t n, Steps im s n n t ∧ n ≤ 86 ∧ t.pc = TopCombine.loc b 141 ∧
      t.getReg .x4 = addr (j - 1) ∧ t.getReg .x7 = 1 ∧
      RegsPreserved [.x4, .x7, .x8, .x9, .x13, .x14, .x15] s t ∧
      TopBatch.read t (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5 ∧
      half t (frameAt j 48) 0 = outAt j ∧
      TopBatch.read t (0x92000 + 64 * j + 52) = outAt j + 4 * (loneB es (List.range 5)).length ∧
      TopBatch.Output t (outAt j) ((loneB es (List.range 5)).map fun i => (lists j).toNat + 32 * i) ∧
      (∀ z : Word, (z.toNat + 8 ≤ 0x92000 + 64 * j + 44 ∨ 0x92000 + 64 * j + 56 ≤ z.toNat) →
        (z.toNat + 8 ≤ outAt j ∨ outAt j + 20 ≤ z.toNat) → t.getMem z = s.getMem z) := by
  obtain ⟨A8, D4, AD, DL, AL⟩ := out_facts j hj'
  rw [cap_tip hj] at AD DL
  have rd (off k : Nat) (ho : off < 64) (al : off % 8 = 0) (hk : k < 2) :=
    read_frame s hj' ho al k hk
  have flags : ∀ i (h : i < es.length),
      TopBatch.read s ((lists j).toNat + 32 * i + 28) = flag (es.map Ent.v) es[i].v :=
    fun i h => read_slot node i h (by omega) A8
  have tip : TopBatch.Tip s (0x92000 + 64 * j) (lists j).toNat 5 (outAt j) := by
    refine ⟨⟨p4, by omega, by omega⟩, ?_, by omega, ?_, ?_, ?_, ?_, by omega, D4, by omega,
      by omega, by omega⟩
    · rw [p4, p6]; intro e
      have := congrArg BitVec.toNat e
      rw [addr_nat' hj', addr_nat' (by omega)] at this; omega
    · have r := rd 16 0 (by omega) rfl (by omega)
      try simp only [Nat.mul_zero, Nat.add_zero] at r
      rw [r, st.left, if_neg (by omega)]
    · have r := rd 0 0 (by omega) rfl (by omega)
      try simp only [Nat.mul_zero, Nat.add_zero] at r
      exact r.trans node.start
    · have r := rd 0 1 (by omega) rfl (by omega)
      try simp only [Nat.add_zero, Nat.mul_one] at r
      rw [r]; have := node.finish; rw [len] at this; exact this
    · have r := rd 48 0 (by omega) rfl (by omega)
      try simp only [Nat.mul_zero, Nat.add_zero] at r
      exact r.trans out
  obtain ⟨t, run, fin⟩ := TopBatch.finish_tip c.batch.batch pc (by rw [p7]; decide) tip
  have next : TopBatch.w (0x92000 + 64 * j - 64) = addr (j - 1) := congrArg _ (by omega)
  have nr : TopBatch.w (0x92000 + 64 * j - 64) ≠ s.getReg .x6 := by
    rw [next, p6]; intro e
    have := congrArg BitVec.toNat e
    rw [addr_nat' (by omega), addr_nat' (by omega)] at this; omega
  have surv := survivors_lone len flags
  have slen := TopBatch.survivors_length (TopBatch.tipItems s (lists j).toNat 5)
  rw [TopBatch.item_count] at slen
  refine ⟨t, _, run, ?_, ?_, ?_, ?_, fin.regs, fin.complete, ?_, ?_, ?_, ?_⟩
  · unfold TopBatch.tipCost TopBatch.endCost; split <;> omega
  · rw [fin.pc, if_neg nr, seek_pc]
  · rw [fin.cursor, next]
  · rw [fin.mode, if_neg nr]
  · have kept := fin.words (0x92000 + 64 * j + 48) ⟨by omega, by omega⟩ (by omega)
      (by omega) (.inl (by omega))
    have prev := rd 48 0 (by omega) rfl (by omega)
    have curr := read_frame t hj' (show 48 < 64 by decide) rfl 0 (by decide)
    exact curr.symm.trans (kept.trans (prev.trans out))
  · rw [fin.used, surv, List.length_map]
  · rw [← surv]; exact fin.data
  · intro z h1 h2; exact fin.mem z h1 h2

theorem tip_end (c : HT3.Matched.Blocks im b) {s : MachineState} {j : Nat} {es : List Ent}
    (hj : 412 ≤ j) (hj' : j < 824) (pc : s.pc = TopCombine.loc b 300)
    (p4 : s.getReg .x4 = addr j) (p6 : s.getReg .x6 = addr 1) (p7 : s.getReg .x7 = 1)
    (st : Static s j) (out : half s (frameAt j 48) 0 = outAt j)
    (node : Node s j es tipLR 5) (len : es.length = 5) :
    ∃ t n, Steps im s n n t ∧ n ≤ 86 ∧ t.pc = TopCombine.loc b 141 ∧
      t.getReg .x4 = addr (j - 1) ∧ t.getReg .x7 = 1 ∧
      RegsPreserved [.x4, .x7, .x8, .x9, .x13, .x14, .x15] s t ∧
      TopBatch.read t (0x92000 + 64 * j + 44) = (lists j).toNat + 32 * 5 ∧
      TopBatch.read t (0x92000 + 64 * j + 52) = outAt j + 4 * (loneB es (List.range 5)).length ∧
      TopBatch.Output t (outAt j) ((loneB es (List.range 5)).map fun i => (lists j).toNat + 32 * i) ∧
      (∀ z : Word, (z.toNat + 8 ≤ 0x92000 + 64 * j + 44 ∨ 0x92000 + 64 * j + 56 ≤ z.toNat) →
        (z.toNat + 8 ≤ outAt j ∨ outAt j + 20 ≤ z.toNat) → t.getMem z = s.getMem z) := by
  obtain ⟨t, n, run, steps, pc', frame, mode, regs, complete, -, used, data, mem⟩ :=
    tip_end_layout c hj hj' pc p4 p6 p7 st out node len
  exact ⟨t, n, run, steps, pc', frame, mode, regs, complete, used, data, mem⟩

#print axioms survivors_lone
#print axioms tip_end_layout
#print axioms tip_end

end Alias29.U2752.Top.Mem
