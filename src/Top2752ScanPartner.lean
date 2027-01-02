import Top2752ScanQueue
import Top2752ScanSeek
import TopSeekRows
import TopSeekPartner

/-!
# The partner scan from `have` at a represented join

Status: proves the machine run from `have` to `matched` or back to seek, with the scanned labels
read as numbers; not shown: the link to the model's queue (`partner_step`, below, does that).

Statement (`scan_run`). At `have` (`TopSeek.loc base 24`) for half-step `t` of join `P`
(`1 ≤ P < 412`), let x4 = frame `P`, x9 = the drawing child `D = 2P + t mod 2`, x8 = the partner
child `O = partnerFrame P t`, x13 = `t`, x14 = `t mod 2`, x16 = slot `k` of `O`, x7 = 0, with both
STARTs at their lists, `t/2 < capacity D` and `k ≤ partners t ≤ capacity O`. Let `a` be the LABEL
of slot `t/2` of `D` and `b m` the LABEL of slot `m` of `O`. Then in at most
`15 + 4·(partners t − k)` steps, keeping x4, the scratch-safe registers and all memory except the
STEP/CUR word of `P`, the machine either
* reaches seek with `b m ≠ a` for all `k ≤ m < partners t`, STEP = `t + 1` and CUR = 0; or
* reaches `matched` (`loc base 99`) at the first `i ≥ k` with `b i = a`, STEP unchanged,
  CUR = slot `i + 1` of `O`, and x17, x18 the left and right slots of the pair.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (Kept field loc)
set_option autoImplicit false

private theorem facts : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

/-! ### Words -/

theorem first_half (m : MachineState) (p : Word) :
    TopSeek.first m p = BitVec.ofNat 64 (half m p 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.first, BitVec.toNat_setWidth, BitVec.toNat_ofNat, half]

theorem label_half (m : MachineState) (p : Word) :
    TopSeek.label m p = BitVec.ofNat 64 (half m (p + 24) 0) := by
  unfold TopSeek.label TopSeek.word half
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide)),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (BitVec.isLt _) (by decide))]
  rfl

private theorem frame0 (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

theorem half_lt (m : MachineState) (p : Word) (k : Nat) : half m p k < 2^32 := BitVec.isLt _

theorem ofNat_half_inj {m m' : MachineState} {p p' : Word} {k k' : Nat}
    (h : BitVec.ofNat 64 (half m p k) = BitVec.ofNat 64 (half m' p' k')) :
    half m p k = half m' p' k' := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (half_lt _ _ _) (by decide)),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (half_lt _ _ _) (by decide))] at this
  exact this

theorem slot_toNat {j i : Nat} (h : (lists j).toNat + 32 * i < 2^64) :
    (slotAt j i).toNat = (lists j).toNat + 32 * i := by
  rw [slotAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem slot_add (j i n : Nat) :
    slotAt j i + BitVec.ofNat 64 (32 * n) = slotAt j (i + n) := by
  rw [slotAt, slotAt, ← BitVec.ofNat_add]
  congr 1
  ring

theorem ofNat_bne (t : Nat) (ht : t < 2) :
    (BitVec.ofNat 64 t != 0) = decide (t = 1) := by
  interval_cases t <;> rfl

/-! ### The machine run -/

variable {im : Image} {base : Word} {s : MachineState}

/-- The registers at `have` for half-step `t` of join `P` with the partner cursor at `k`. -/
structure Have (s : MachineState) (P t k : Nat) : Prop where
  frame : s.getReg .x4 = addr P
  draw : s.getReg .x9 = addr (2 * P + t % 2)
  other : s.getReg .x8 = addr (partnerFrame P t)
  step : s.getReg .x13 = BitVec.ofNat 64 t
  side : s.getReg .x14 = BitVec.ofNat 64 (t % 2)
  cursor : s.getReg .x16 = slotAt (partnerFrame P t) k
  mode : s.getReg .x7 = 0

theorem scan_run (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 24) {P t k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (h : Have s P t k)
    (dStart : startOf s (2 * P + t % 2) = (lists (2 * P + t % 2)).toNat)
    (oStart : startOf s (partnerFrame P t) = (lists (partnerFrame P t)).toNat)
    (capD : t / 2 < HT3.Frames.capacity (2 * P + t % 2))
    (capO : partners t ≤ HT3.Frames.capacity (partnerFrame P t)) (hk : k ≤ partners t) :
    ∃ u n, Steps im s n n u ∧ n ≤ 15 + 4 * (partners t - k) ∧ u.getReg .x4 = addr P ∧
      RegsPreserved TopSeek.scratch s u ∧
      (∀ p, p ≠ frameAt P 24 → u.getMem p = s.getMem p) ∧
      ((u.pc = base ∧
          (∀ m, k ≤ m → m < partners t → half s (slotAt (partnerFrame P t) m + 24) 0 ≠
            half s (slotAt (2 * P + t % 2) (t / 2) + 24) 0) ∧
          stepOf u P = t + 1 ∧ curOf u P = 0) ∨
        ∃ i, k ≤ i ∧ i < partners t ∧
          half s (slotAt (partnerFrame P t) i + 24) 0 =
            half s (slotAt (2 * P + t % 2) (t / 2) + 24) 0 ∧
          (∀ m, k ≤ m → m < i → half s (slotAt (partnerFrame P t) m + 24) 0 ≠
            half s (slotAt (2 * P + t % 2) (t / 2) + 24) 0) ∧
          u.pc = loc base 99 ∧ stepOf u P = stepOf s P ∧
          curOf u P = (slotAt (partnerFrame P t) (i + 1)).toNat ∧
          u.getReg .x17 = (if t % 2 = 1 then slotAt (partnerFrame P t) i
            else slotAt (2 * P + t % 2) (t / 2)) ∧
          u.getReg .x18 = (if t % 2 = 1 then slotAt (2 * P + t % 2) (t / 2)
            else slotAt (partnerFrame P t) i)) := by
  set D := 2 * P + t % 2 with hD
  set O := partnerFrame P t with hO
  have t2 : t % 2 < 2 := Nat.mod_lt _ (by decide)
  have hDl : D < 824 := by omega
  have hOl : O < 824 := by rw [hO, partnerFrame]; split <;> omega
  obtain ⟨D1, D2, D3⟩ := facts D hDl
  obtain ⟨O1, O2, O3⟩ := facts O hOl
  have pt : partners t = t / 2 + t % 2 := rfl
  have tl : t < 2^21 := by omega
  -- range
  have lazy : TopSeek.batch s = false := by rw [TopSeek.batch, h.mode]; rfl
  obtain ⟨v, run1, pc1, rg⟩ := TopSeek.range c pc (by rw [h.other]; exact span_frame hOl)
    (by rw [h.draw]; exact span_frame hDl)
  simp only [TopSeek.rowCost, TopSeek.rowPC, lazy, Bool.false_and, Bool.false_eq_true,
    if_false] at run1 pc1
  have startD : TopSeek.startAt s .x9 = BitVec.ofNat 64 (lists D).toNat := by
    rw [TopSeek.startAt, first_half, h.draw, ← frame0, ← startOf, dStart]
  have startO : TopSeek.startAt s .x8 = BitVec.ofNat 64 (lists O).toNat := by
    rw [TopSeek.startAt, first_half, h.other, ← frame0, ← startOf, oStart]
  have disp : (TopSeek.displacement s).toNat = 32 * (t / 2) := by
    rw [TopSeek.displacement, h.step, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 2^64), Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, show (2 : Nat)^1 = 2 from rfl, show (2 : Nat)^5 = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have sideN : (s.getReg .x14 <<< (5 : Nat)).toNat = 32 * (t % 2) := by
    rw [h.side, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t % 2 < 2^64),
      Nat.shiftLeft_eq, show (2 : Nat)^5 = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have drawE : v.getReg .x20 = slotAt D (t / 2) := by
    rw [rg.drawPtr, TopSeek.current, startD]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, disp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (lists D).toNat < 2^64),
      slot_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have stopN : (v.getReg .x22).toNat = (lists O).toNat + 32 * partners t := by
    rw [rg.stop]
    simp only [TopSeek.clipped, lazy, Bool.false_and, Bool.false_eq_true, if_false]
    rw [TopSeek.limit, startO, BitVec.toNat_add, BitVec.toNat_add, disp, sideN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (lists O).toNat < 2^64), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  -- label read
  obtain ⟨w, run2, pc2, kw, w4, w13, w14, w16, w20, w21, w22⟩ := TopSeek.scan c pc1 (by
    rw [drawE]
    refine ⟨?_, ?_⟩ <;> rw [slot_toNat (by omega)]
    · omega
    · rw [show MEMORY_BYTES = 16777216 from rfl]; omega)
  have memv (p : Word) : v.getMem p = s.getMem p := by
    unfold MachineState.getMem; rw [rg.mem]
  have (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) (p : Word) : w.getMem p = s.getMem p := by
    unfold MachineState.getMem; rw [kw.mem]; exact memv p
  have lblW (p : Word) : TopSeek.label w p = BitVec.ofNat 64 (half s (p + 24) 0) := by
    rw [label_half, half, half, (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]
  have x21 : w.getReg .x21 = BitVec.ofNat 64 (half s (slotAt D (t / 2) + 24) 0) := by
    rw [w21, drawE, label_half, half, half, memv]
  have x4w : w.getReg .x4 = addr P := by rw [w4, rg.frame, h.frame]
  have x16w : w.getReg .x16 = slotAt O k := by rw [w16, rg.cursor, h.cursor]
  have slotW (i : Nat) : TopSeek.slot w i = slotAt O (k + i) := by
    rw [TopSeek.slot, x16w, slot_add]
  -- scan
  obtain ⟨u, n, run3, hn, res⟩ := TopSeek.partners c pc2 (by rw [x4w]; exact span_frame (by omega))
    (partners t - k) (by
      rw [x16w]
      refine ⟨?_, ?_⟩ <;> rw [slot_toNat (by omega)]
      · omega
      · rw [show MEMORY_BYTES = 16777216 from rfl]; omega)
    (by rw [w22, stopN, x16w, slot_toNat (by omega)]; omega)
  have stA : TopSeek.stateAddr w = frameAt P 24 := by rw [TopSeek.stateAddr, x4w]; rfl
  have regsU (wr : RegsPreserved TopSeek.scratch w u) : RegsPreserved TopSeek.scratch s u :=
    (rg.regs.trans kw.regs (fun _ h => h) (fun _ h => h)).trans wr (fun _ h => h) (fun _ h => h)
  have skipped (m : Nat) (no : TopSeek.Skipped w m) : ∀ i, k ≤ i → i < k + m →
      half s (slotAt O i + 24) 0 ≠ half s (slotAt D (t / 2) + 24) 0 := by
    intro i h1 h2 e
    have := (no (i - k) (by omega)).2
    rw [x21, slotW, lblW, show k + (i - k) = i by omega, e] at this
    exact this rfl
  refine ⟨u, 9 + 1 + n, (run1.trans run2).trans run3, by omega, ?_⟩
  rcases res with ⟨no, upc, wr⟩ | ⟨i, hi, no, hit, upc, wr, u17, u18⟩
  · refine ⟨wr.frame.trans x4w, regsU wr.regs, fun p hp => ?_, Or.inl ⟨upc, ?_, ?_, ?_⟩⟩
    · rw [wr.keep p (by rw [stA]; exact hp), (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]
    · intro m h1 h2; exact skipped _ no m h1 (by omega)
    · rw [stepOf, half, ← stA, wr.stored, TopSeek.incWord, stA,
        (WordMem.extractWord32_replaceWord32_other _ _).2,
        (WordMem.extractWord32_replaceWord32_same _ _).1, w13, rg.step, h.step]
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : t < 2^64), Nat.mod_eq_of_lt (by omega : t + 1 < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    · rw [curOf, half, ← stA, wr.stored, TopSeek.incWord,
        (WordMem.extractWord32_replaceWord32_same _ _).2]
      rfl
  · refine ⟨wr.frame.trans x4w, regsU wr.regs, fun p hp => ?_, Or.inr ⟨k + i, by omega, by omega,
      ?_, fun m h1 h2 => skipped _ no m h1 (by omega), upc, ?_, ?_, ?_, ?_⟩⟩
    · rw [wr.keep p (by rw [stA]; exact hp), (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]
    · rw [x21, slotW, lblW] at hit
      exact (ofNat_half_inj hit).symm
    · rw [stepOf, half, ← stA, wr.stored, (WordMem.extractWord32_replaceWord32_other _ _).2, stA,
        (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]
      rfl
    · rw [curOf, half, ← stA, wr.stored, (WordMem.extractWord32_replaceWord32_same _ _).2, slotW,
        show (32 : Word) = BitVec.ofNat 64 (32 * 1) from rfl, slot_add,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
          rw [slot_toNat (by omega)]; omega), Nat.add_assoc]
    · rw [u17, w14, rg.side, h.side, ofNat_bne _ t2, slotW, w20, drawE]
      by_cases e : t % 2 = 1 <;> simp [e]
    · rw [u18, w14, rg.side, h.side, ofNat_bne _ t2, slotW, w20, drawE]
      by_cases e : t % 2 = 1 <;> simp [e]

/-! ### The queue -/

private theorem pair_tail {j t i : Nat} {X Y : List Ent} (e : t % 2 = 0)
    (hX : t / 2 < X.length) (hY : t / 2 ≤ Y.length) :
    (scanList (fun i => agree j X[t / 2].v (Y.getD i default).v) (i + 1) (partners t)).map
        (fun i => (t / 2, i)) =
      (newP j X Y t).filter (fun p => decide (i + 1 ≤ partnerIdx t p)) :=
  (queue_even e hX hY).symm

/-- `scan_run` read against two represented children: the run follows the queue
`(newP P X Y t).filter (k ≤ partnerIdx t ·)`. It reaches seek exactly when the queue is
empty, and otherwise reaches `matched` with x17, x18 the slots of its head `p` and CUR past `p`;
the rest of the queue is the filter from `partnerIdx t p + 1`. -/
theorem partner_step (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 24) {P t k : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (h : Have s P t k) {X Y : List Ent}
    {lX lY : Nat → Ent → Nat × Nat} {cX cY : Nat}
    (nX : Node s (2 * P) X lX cX) (nY : Node s (2 * P + 1) Y lY cY)
    (capX : cX ≤ HT3.Frames.capacity (2 * P)) (capY : cY ≤ HT3.Frames.capacity (2 * P + 1))
    (lenX : X.length = t / 2 + 1) (lenY : Y.length = (t + 1) / 2) (hk : k ≤ partners t) :
    ∃ u n, Steps im s n n u ∧ n ≤ 15 + 4 * (partners t - k) ∧ u.getReg .x4 = addr P ∧
      RegsPreserved TopSeek.scratch s u ∧
      (∀ p, p ≠ frameAt P 24 → u.getMem p = s.getMem p) ∧
      (((newP P X Y t).filter (fun p => decide (k ≤ partnerIdx t p)) = [] ∧ u.pc = base ∧
          stepOf u P = t + 1 ∧ curOf u P = 0) ∨
        ∃ p q', (newP P X Y t).filter (fun p => decide (k ≤ partnerIdx t p)) = p :: q' ∧
          p.1 < X.length ∧ p.2 < Y.length ∧ partnerIdx t p < partners t ∧
          u.pc = loc base 99 ∧ stepOf u P = stepOf s P ∧
          curOf u P = (slotAt (partnerFrame P t) (partnerIdx t p + 1)).toNat ∧
          u.getReg .x17 = slotAt (2 * P) p.1 ∧ u.getReg .x18 = slotAt (2 * P + 1) p.2 ∧
          q' = (newP P X Y t).filter (fun p' => decide (partnerIdx t p + 1 ≤ partnerIdx t p'))) := by
  have bX := nX.bound
  have bY := nY.bound
  have hP2' : (2 * P) / 2 = P := by omega
  have hP1' : (2 * P + 1) / 2 = P := by omega
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · have eD : 2 * P + t % 2 = 2 * P := by omega
    have eO : partnerFrame P t = 2 * P + 1 := by rw [partnerFrame, if_pos e]
    have c1 : ¬ (t % 2 = 1) := by omega
    have pt : partners t = t / 2 := by unfold partners; omega
    have hX : t / 2 < X.length := by omega
    have hY : t / 2 ≤ Y.length := by omega
    obtain ⟨u, n, run, hn, u4, regs, mem, res⟩ := scan_run c pc hP hP2 h
      (by rw [eD]; exact nX.start) (by rw [eO]; exact nY.start) (by rw [eD]; omega)
      (by rw [eO, pt]; omega) hk
    simp only [eD, eO, c1, if_false] at res
    have lab (m : Nat) (hm : m < partners t) :
        half s (slotAt (2 * P + 1) m + 24) 0 = half s (slotAt (2 * P) (t / 2) + 24) 0 ↔
          agree P X[t / 2].v (Y.getD m default).v = true := by
      have hmY : m < Y.length := by omega
      rw [(nY.slots m hmY).label, (nX.slots (t / 2) hX).label, hP2', hP1', agree,
        List.getD_eq_getElem _ _ hmY, beq_iff_eq]
      exact eq_comm
    have q0 := queue_even (j := P) (c := k) e hX hY
    refine ⟨u, n, run, hn, u4, regs, mem, ?_⟩
    rcases res with ⟨upc, no, st, cu⟩ | ⟨i, h1, h2, hit, no, upc, st, cu, u17, u18⟩
    · refine Or.inl ⟨?_, upc, st, cu⟩
      rw [q0, scanList_skip (i := partners t) hk (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m b).2 hgm))), scanList_ge le_rfl, List.map_nil]
    · have gi : agree P X[t / 2].v (Y.getD i default).v = true := (lab i h2).1 hit
      have sk := scanList_skip (B := partners t) h1 (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m (by omega)).2 hgm)))
      rw [scanList_step h2, if_pos gi] at sk
      refine Or.inr ⟨(t / 2, i), _, by rw [q0, sk, List.map_cons], by omega, by omega,
        by simp [partnerIdx, e]; omega, upc, st, ?_, u17, u18, ?_⟩
      · rw [cu, eO]; simp [partnerIdx, e]
      · have : partnerIdx t (t / 2, i) = i := by simp [partnerIdx, e]
        rw [this]
        exact pair_tail e hX hY
  · have eD : 2 * P + t % 2 = 2 * P + 1 := by omega
    have eO : partnerFrame P t = 2 * P := by rw [partnerFrame, if_neg (by omega)]
    have pt : partners t = t / 2 + 1 := by unfold partners; omega
    have hY : t / 2 < Y.length := by omega
    have hX : t / 2 + 1 ≤ X.length := by omega
    obtain ⟨u, n, run, hn, u4, regs, mem, res⟩ := scan_run c pc hP hP2 h
      (by rw [eD]; exact nY.start) (by rw [eO]; exact nX.start) (by rw [eD]; omega)
      (by rw [eO, pt]; omega) hk
    simp only [eO, e, if_true] at res
    have lab (m : Nat) (hm : m < partners t) :
        half s (slotAt (2 * P) m + 24) 0 = half s (slotAt (2 * P + 1) (t / 2) + 24) 0 ↔
          agree P (X.getD m default).v Y[t / 2].v = true := by
      have hmX : m < X.length := by omega
      rw [(nX.slots m hmX).label, (nY.slots (t / 2) hY).label, hP2', hP1', agree,
        List.getD_eq_getElem _ _ hmX, beq_iff_eq]
    have q0 := queue_odd (j := P) (c := k) e hY hX
    refine ⟨u, n, run, hn, u4, regs, mem, ?_⟩
    rcases res with ⟨upc, no, st, cu⟩ | ⟨i, h1, h2, hit, no, upc, st, cu, u17, u18⟩
    · refine Or.inl ⟨?_, upc, st, cu⟩
      rw [q0, scanList_skip (i := partners t) hk (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m b).2 hgm))), scanList_ge le_rfl, List.map_nil]
    · have gi : agree P (X.getD i default).v Y[t / 2].v = true := (lab i h2).1 hit
      have sk := scanList_skip (B := partners t) h1 (fun m a b =>
        Bool.eq_false_iff.mpr (fun hgm => no m a b ((lab m (by omega)).2 hgm)))
      rw [scanList_step h2, if_pos gi] at sk
      refine Or.inr ⟨(i, t / 2), _, by rw [q0, sk, List.map_cons], by omega, by omega,
        by simp [partnerIdx, e]; omega, upc, st, ?_, u17, u18, ?_⟩
      · rw [cu, eO]; simp [partnerIdx, e]
      · have : partnerIdx t (i, t / 2) = i := by simp [partnerIdx, e]
        rw [this]
        exact (queue_odd e hY hX).symm

#print axioms scan_run
#print axioms partner_step

end Alias29.U2752.Top.Mem
