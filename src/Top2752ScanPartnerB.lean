import Top2752ScanPartner
import Top2752ScanHave

/-!
# The partner scan from `have` in recovery mode

Status: proves the machine run from `have` to `matched` or back to seek in batch mode (x7 = 1),
with the scanned labels read as numbers; not shown: the link to the model's queue (`moreB`).

Definitions. `compOf m j`: the COMPLETE word of frame `j` (offset 44). `bound t k nD nO`: the
end of the scan, `min (partners t) nO` when the draw `t / 2` is below `nD`, else `k` (no scan).

Statement (`scan_run_b`). At `have` (`TopSeek.loc base 24`) for half-step `t` of join `P`
(`1 ≤ P < 412`), with the registers of `HaveB` (as `Have`, but x7 = 1), both STARTs at their
lists, COMPLETE of the drawing child `D` at `nD` slots and of the partner child `O` at `nO`
slots (`nD ≤ capacity D`, `nO ≤ capacity O`), `t < 2^20` and `k ≤ min (partners t) nO`, let `B`
be `bound t k nD nO`, `a` the LABEL of slot `t/2` of `D` and `b m` the LABEL of slot `m` of `O`.
Then in at most `20 + 4·(B − k)` steps, keeping x4, the scratch-safe registers and all memory
except the STEP/CUR word of `P`, the machine either
* reaches seek with `b m ≠ a` for all `k ≤ m < B`, STEP = `t + 1` and CUR = 0; or
* reaches `matched` (`loc base 99`) at the first `i ≥ k`, `i < B`, with `b i = a`, STEP unchanged,
  CUR = slot `i + 1` of `O`, and x17, x18 the left and right slots of the pair.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

variable {im : Image} {base : Word} {s : MachineState}

private theorem facts : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

/-- The COMPLETE word of frame `j`. -/
def compOf (m : MachineState) (j : Nat) := half m (frameAt j 40) 1

/-- The end of the scan in batch mode. -/
def bound (t k nD nO : Nat) : Nat := if t / 2 < nD then min (partners t) nO else k

structure HaveB (s : MachineState) (P t k : Nat) : Prop where
  frame : s.getReg .x4 = addr P
  draw : s.getReg .x9 = addr (2 * P + t % 2)
  other : s.getReg .x8 = addr (partnerFrame P t)
  step : s.getReg .x13 = BitVec.ofNat 64 t
  side : s.getReg .x14 = BitVec.ofNat 64 (t % 2)
  cursor : s.getReg .x16 = slotAt (partnerFrame P t) k
  mode : s.getReg .x7 = 1

private theorem frame0 (j : Nat) : frameAt j 0 = addr j := by
  simp [frameAt]

theorem complete_half (m : MachineState) {r : Reg} {j : Nat} (h : m.getReg r = addr j) :
    TopSeek.complete m r = BitVec.ofNat 64 (compOf m j) := by
  rw [TopSeek.complete, h, show (44 : Nat) = 4 * 11 from rfl, word_half m _ 11 (by decide)]
  rfl

theorem scan_run_b (c : CodeAt im base TopSeek.code) (pc : s.pc = loc base 24) {P t k nD nO : Nat}
    (hP : 1 ≤ P) (hP2 : P < 412) (h : HaveB s P t k)
    (dStart : startOf s (2 * P + t % 2) = (lists (2 * P + t % 2)).toNat)
    (oStart : startOf s (partnerFrame P t) = (lists (partnerFrame P t)).toNat)
    (dComp : compOf s (2 * P + t % 2) = (lists (2 * P + t % 2)).toNat + 32 * nD)
    (oComp : compOf s (partnerFrame P t) = (lists (partnerFrame P t)).toNat + 32 * nO)
    (capD : nD ≤ HT3.Frames.capacity (2 * P + t % 2))
    (capO : nO ≤ HT3.Frames.capacity (partnerFrame P t)) (ht : t < 2^20)
    (hk : k ≤ partners t) (hk' : k ≤ nO) :
    ∃ u n, Steps im s n n u ∧ n ≤ 20 + 4 * (bound t k nD nO - k) ∧ u.getReg .x4 = addr P ∧
      RegsPreserved TopSeek.scratch s u ∧
      (∀ p, p ≠ frameAt P 24 → u.getMem p = s.getMem p) ∧
      ((u.pc = base ∧
          (∀ m, k ≤ m → m < bound t k nD nO → half s (slotAt (partnerFrame P t) m + 24) 0 ≠
            half s (slotAt (2 * P + t % 2) (t / 2) + 24) 0) ∧
          stepOf u P = t + 1 ∧ curOf u P = 0) ∨
        ∃ i, k ≤ i ∧ i < bound t k nD nO ∧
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
  -- range
  have batch : TopSeek.batch s = true := by rw [TopSeek.batch, h.mode]; rfl
  obtain ⟨v, run1, pc1, rg⟩ := TopSeek.range c pc (by rw [h.other]; exact span_frame hOl)
    (by rw [h.draw]; exact span_frame hDl)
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
  have curN : (TopSeek.current s).toNat = (lists D).toNat + 32 * (t / 2) := by
    rw [TopSeek.current, startD, BitVec.toNat_add, disp, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (lists D).toNat < 2^64), Nat.mod_eq_of_lt (by omega)]
  have limN : (TopSeek.limit s).toNat = (lists O).toNat + 32 * partners t := by
    rw [TopSeek.limit, startO, BitVec.toNat_add, BitVec.toNat_add, disp, sideN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (lists O).toNat < 2^64), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have compD : (TopSeek.complete s .x9).toNat = (lists D).toNat + 32 * nD := by
    rw [complete_half s h.draw, BitVec.toNat_ofNat, dComp, Nat.mod_eq_of_lt (by omega)]
  have compO : (TopSeek.complete s .x8).toNat = (lists O).toNat + 32 * nO := by
    rw [complete_half s h.other, BitVec.toNat_ofNat, oComp, Nat.mod_eq_of_lt (by omega)]
  have longE : TopSeek.long s = decide (nD ≤ t / 2) := by
    rw [TopSeek.long, BitVec.ult, curN, compD]
    by_cases e : nD ≤ t / 2
    · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl
  have withinE : TopSeek.within s = decide (partners t < nO) := by
    rw [TopSeek.within, BitVec.ult, limN, compO]
    by_cases e : partners t < nO
    · rw [decide_eq_true e, decide_eq_true (by omega)]
    · rw [decide_eq_false e, decide_eq_false (by omega)]
  have memv (p : Word) : v.getMem p = s.getMem p := by
    unfold MachineState.getMem; rw [rg.mem]
  have x4v : v.getReg .x4 = addr P := by rw [rg.frame, h.frame]
  have stV : TopSeek.stateAddr v = frameAt P 24 := by rw [TopSeek.stateAddr, x4v]; rfl
  by_cases lg : nD ≤ t / 2
  · -- a draw past the complete list advances at once
    have bnd : bound t k nD nO = k := by rw [bound, if_neg (by omega)]
    simp only [TopSeek.rowCost, TopSeek.rowPC, batch, longE, decide_eq_true lg, Bool.true_and,
      ↓reduceIte] at run1 pc1
    obtain ⟨u, run2, upc, wr, u13⟩ := TopSeek.advance c pc1 (by rw [x4v]; exact span_frame (by omega))
    refine ⟨u, 11 + 4, run1.trans run2, by omega, wr.frame.trans x4v,
      rg.regs.trans wr.regs (fun _ h => h) (fun _ h => h), fun p hp => ?_, Or.inl ⟨upc, ?_, ?_, ?_⟩⟩
    · rw [wr.keep p (by rw [stV]; exact hp), memv]
    · intro m h1 h2; rw [bnd] at h2; omega
    · rw [stepOf, half, ← stV, wr.stored, TopSeek.incWord, stV,
        (WordMem.extractWord32_replaceWord32_other _ _).2,
        (WordMem.extractWord32_replaceWord32_same _ _).1, rg.step, h.step]
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : t < 2^64), Nat.mod_eq_of_lt (by omega : t + 1 < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    · rw [curOf, half, ← stV, wr.stored, TopSeek.incWord,
        (WordMem.extractWord32_replaceWord32_same _ _).2]
      rfl
  · have bnd : bound t k nD nO = min (partners t) nO := by rw [bound, if_pos (by omega)]
    have short : TopSeek.long s = false := by rw [longE, decide_eq_false lg]
    have cost1 : TopSeek.rowCost s ≤ 14 := by
      simp only [TopSeek.rowCost, batch, short, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    simp only [TopSeek.rowPC, batch, short, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at pc1
    have drawE : v.getReg .x20 = slotAt D (t / 2) := by
      rw [rg.drawPtr]
      apply BitVec.eq_of_toNat_eq
      rw [curN, slot_toNat (by omega)]
    have stopN : (v.getReg .x22).toNat = (lists O).toNat + 32 * min (partners t) nO := by
      rw [rg.stop]
      by_cases w : partners t < nO
      · rw [TopSeek.clipped, if_neg (by simp [batch, short, withinE, w]), limN,
          Nat.min_eq_left (by omega)]
      · rw [TopSeek.clipped, if_pos (by simp [batch, short, withinE, w]), compO,
          Nat.min_eq_right (by omega)]
    -- label read
    obtain ⟨w, run2, pc2, kw, w4, w13, w14, w16, w20, w21, w22⟩ := TopSeek.scan c pc1 (by
      rw [drawE]
      refine ⟨?_, ?_⟩ <;> rw [slot_toNat (by omega)]
      · omega
      · rw [show MEMORY_BYTES = 16777216 from rfl]; omega)
    have (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl) (p : Word) : w.getMem p = s.getMem p := by
      unfold MachineState.getMem; rw [kw.mem]; exact memv p
    have lblW (p : Word) : TopSeek.label w p = BitVec.ofNat 64 (half s (p + 24) 0) := by
      rw [label_half, half, half, (repeat first | (refine Eq.trans (if_pos ?_) ?_; focus (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES]; (try omega); done)) | (refine Eq.trans (if_neg ?_) ?_; focus (intro h; have h' := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] at h'; omega)); try rfl)]
    have x21 : w.getReg .x21 = BitVec.ofNat 64 (half s (slotAt D (t / 2) + 24) 0) := by
      rw [w21, drawE, label_half, half, half, memv]
    have x4w : w.getReg .x4 = addr P := by rw [w4, x4v]
    have x16w : w.getReg .x16 = slotAt O k := by rw [w16, rg.cursor, h.cursor]
    have slotW (i : Nat) : TopSeek.slot w i = slotAt O (k + i) := by
      rw [TopSeek.slot, x16w, slot_add]
    -- scan
    obtain ⟨u, n, run3, hn, res⟩ := TopSeek.partners c pc2 (by rw [x4w]; exact span_frame (by omega))
      (min (partners t) nO - k) (by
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
    refine ⟨u, TopSeek.rowCost s + 1 + n, (run1.trans run2).trans run3, by rw [bnd]; omega, ?_⟩
    rw [bnd]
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

#print axioms scan_run_b

end Alias29.U2752.Top.Mem
