import SignLogHT3JoinSnap2752

/-!
The mode-one control paths at a join `f` (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design", events 1, 2 and 4).

* `JAt.full` : a full join reaches `loc 159` in 4 steps.
* `JAt.fresh` : with no saved cursor, either `batch_draw` finds the draw done and reaches
  `loc 159` in 25 steps, or the range at `loc 24` starts at partner 0 after 26 steps.
* `JAt.live` : with a saved cursor at partner `i`, the range starts at partner `i` after 15 steps.
* `JAt.advance` : from `loc 51` the advance returns to the seek in 4 steps with STEP one higher
  and no cursor.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span Kept word)

variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem HeapUpTo.congr (h : HeapUpTo f q s c st cur) (e : u.mem = s.mem) : HeapUpTo f q u c st cur := by
  have g (a : Word) : u.getMem a = s.getMem a := by simp only [MachineState.getMem, e]
  have w (a : Word) (d : Nat) : TopSeek.word u a d = TopSeek.word s a d := by
    simp only [TopSeek.word, g]
  refine ⟨fun j a b => ?_, fun j a b c' => ?_, h.bound, fun j a b c' => ?_, fun j a b c' => ?_,
    fun a n => (g a).trans (h.outside a n)⟩
  · unfold listStart; rw [g]; exact h.start j a b
  · unfold listEnd; rw [g]; exact h.finish j a b c'
  · rw [w]; exact h.step j a b c'
  · rw [w]; exact h.cursor j a b c'

theorem JAt.kept_move (h : JAt b r M pcv f c st cur q s) (keep : Kept s u) (pc : u.pc = pcv')
    (ptr : u.getReg .x4 = frame f) : JAt b r M pcv' f c st cur q u :=
  h.move pc (h.heap.congr keep.mem) (LazyKeep.of_mem keep.mem)
    (fun i hi => keep.regs i (kept_safe (jkept_kept i hi))) (keep.regs .x7 (by decide)) ptr (fun _ _ => rfl)
    h.stepOk h.curOk (fun _ _ => rfl) (fun _ _ => rfl)

/-- The frame words of `f` at the seek. -/
structure FrameWords (q s : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  span : Span (frame f) 64
  nr : frame f ≠ s.getReg .x6
  left : word s (frame f) 16 = frame (2*f)
  endN : (word s (frame f) 4).toNat = listStart q f + 32 * c f
  limN : (word s (frame f) 8).toNat = listStart q f + 32 * cap f
  step : word s (frame f) 24 = BitVec.ofNat 64 (st f)
  stepN : (word s (frame f) 24).toNat = st f
  cursor : word s (frame f) 28 = cur f

theorem JAt.words (h : JAt b r M pcv f c st cur q s) : FrameWords q s f c st cur := by
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have sok := h.stepOk f (by omega) le_rfl
  refine ⟨frame_span (by omega), by rw [h.x6]; exact frame_ne_one lo (by omega), ?_, ?_, ?_,
    h.heap.step f (by omega) le_rfl hf, ?_, h.heap.cursor f (by omega) le_rfl hf⟩
  · rw [word_lo s _ 16 rfl rfl, lo32,
      h.heap.static h.shape (by omega) (by omega) 16 (by decide) (by decide) (by decide) (by decide)]
    have l := h.shape.left f (by omega) (by omega)
    rw [lo32, if_pos hf] at l; exact l
  · rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← h.heap.finish f lo le_rfl (by omega)]; rfl
  · rw [word_lo s _ 8 rfl rfl, lo32,
      h.heap.static h.shape (by omega) (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
    exact h.shape.limit f lo (by omega)
  · rw [h.heap.step f (by omega) le_rfl hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem JAt.full (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (isFull : c f = cap f) :
    ∃ t, Steps im s 4 4 t ∧ JAt b r M (loc b 159) f c st cur q t := by
  have fw := h.words
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, h.ptr]; simpa using fw.nr
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [h.ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [fw.endN, fw.limN, isFull]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code h.pc (by rw [h.ptr]; exact fw.span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, run, h.kept_move keep tpc (x4.trans h.ptr)⟩

theorem drawRegs_of {t : MachineState} (fw : FrameWords q s f c st cur) (hf : f < 412)
    (x9 : t.getReg .x9 = frame (2*f + (word s (frame f) 24).toNat % 2))
    (x8 : t.getReg .x8 = frame (2*f + 1 - (word s (frame f) 24).toNat % 2))
    (x13 : t.getReg .x13 = word s (frame f) 24)
    (x14 : t.getReg .x14 = TopSeek.side (word s (frame f) 24)) : DrawRegs t f (st f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [x9, fw.stepN]; rfl
  · rw [x8, fw.stepN]; rfl
  · rw [x13, fw.step]
  · rw [x14, TopSeek.side, BitVec.toNat_and, fw.stepN, show (1 : Word).toNat = 1 from rfl,
      Nat.and_one_is_mod]

theorem JAt.fresh (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (fresh : cur f = 0) :
    (c (2*f) + c (2*f+1) ≤ st f ∧ ∃ t, Steps im s 25 25 t ∧ JAt b r M (loc b 159) f c st cur q t) ∨
    (st f < c (2*f) + c (2*f+1) ∧ ∃ u, Steps im s 26 26 u ∧ u.pc = loc b 24 ∧ Kept s u ∧
      AtRange q u f (st f) 0) := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (frame f) 4).ult (word s (frame f) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [fw.endN, fw.limN]; omega
  obtain ⟨a, run, apc, keepA, x4, x9, x8, x13, x14⟩ :=
    fresh_dispatch code h.pc h.ptr fw.nr (by omega) fw.span space fw.left
      (by rw [fw.cursor, fresh]) (by rw [h.mode]; decide)
  have regs := drawRegs_of fw hf x9 x8 x13 x14
  have d3 : drawChild f (st f) < 824 := by unfold drawChild; omega
  have o3 : otherChild f (st f) < 824 := by unfold otherChild; omega
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have sok := h.stepOk f (by omega) le_rfl
  have di := done_iff h.heap h.mem h.shape h.top keepA.mem (by omega) hf regs (by omega)
  obtain ⟨t, run2, tpc, row, x16, _⟩ :=
    TopSeek.batch_draw code apc (by rw [regs.partner]; exact frame_span o3)
      (by rw [regs.drawn]; exact frame_span d3)
  by_cases dn : TopSeek.done a = true
  · rw [if_pos dn] at run2 tpc
    refine .inl ⟨di.mp dn, t, run.trans run2, h.kept_move (keepA.trans row.toKept) tpc ?_⟩
    rw [row.frame, x4]
  · rw [if_neg dn] at run2 tpc
    refine .inr ⟨by have := mt di.mpr dn; omega, t, run.trans run2, tpc, keepA.trans row.toKept,
      ⟨by rw [row.frame, x4], by rw [row.draw]; exact regs.drawn,
        by rw [row.other]; exact regs.partner, by rw [row.step]; exact regs.step,
        by rw [row.side]; exact regs.side, ?_⟩⟩
    have o2 : f < otherChild f (st f) := by unfold otherChild; omega
    rw [x16, start_nat h.heap h.mem h.shape h.top keepA.mem regs.partner o2 o3]; ring

theorem JAt.live (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (live : cur f ≠ 0) :
    ∃ u i, Steps im s 15 15 u ∧ u.pc = loc b 24 ∧ Kept s u ∧ AtRange q u f (st f) i ∧
      1 ≤ i ∧ i ≤ owed (st f) ∧ i ≤ c (otherChild f (st f)) ∧ st f < stepCap f ∧
      pos r f (st f) (cur f) = i := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (frame f) 4).ult (word s (frame f) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [fw.endN, fw.limN]; omega
  obtain ⟨lt, i, i1, i2, i3, curN⟩ := h.curOk f (by omega) le_rfl live
  obtain ⟨t, run, tpc, keep, x4, x9, x8, x13, x14, x16⟩ :=
    live_dispatch code h.pc h.ptr fw.nr (by omega) fw.span space fw.left fw.cursor live
  have regs := drawRegs_of fw hf x9 x8 x13 x14
  refine ⟨t, i, run, tpc, keep, ⟨x4, regs.drawn, regs.partner, regs.step, regs.side, ?_⟩,
    i1, i2, i3, lt, pos_of curN⟩
  rw [x16, curN, h.start _ (by unfold otherChild; omega) (by unfold otherChild; omega)]

theorem JAt.advance (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (pc : u.pc = loc b 51) (keep : Kept s u) (x4 : u.getReg .x4 = frame f)
    (x13 : u.getReg .x13 = BitVec.ofNat 64 (st f)) (lt : st f < stepCap f) :
    ∃ t, Steps im u 4 4 t ∧
      JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t := by
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have hu := h.heap.congr keep.mem
  obtain ⟨t, run, tpc, w, _⟩ := TopSeek.advance code pc (by rw [x4]; exact frame_span (by omega))
  have ht := hu.after_advance x4 (by omega) hf x13 (by omega) w
  have sa := stateAddr_frame (s := u) x4
  have keepT : LazyKeep q s t f := fun a _ h24 _ _ => by
    rw [w.keep a (by rw [sa]; exact h24)]; simp only [MachineState.getMem, keep.mem]
  refine ⟨t, run, h.move tpc ht keepT (fun i hi => ?_) ?_ (by rw [w.frame, x4]) (fun _ _ => rfl)
    (fun j a b' => ?_) (fun j a b' => ?_) (fun j e => Function.update_of_ne e _ _)
    (fun j e => Function.update_of_ne e _ _)⟩
  · rw [w.regs i (kept_safe (jkept_kept i hi)), keep.regs i (kept_safe (jkept_kept i hi))]
  · rw [w.regs .x7 (by decide), keep.regs .x7 (by decide)]
  · by_cases e : j = f
    · subst e; rw [Function.update_self]; omega
    · rw [Function.update_of_ne e]; exact h.stepOk j a b'
  · by_cases e : j = f
    · subst e; intro hy; rw [Function.update_self] at hy; exact absurd rfl hy
    · exact curOk_other (f := f) (h.curOk j a b') (by omega) (fun _ _ => le_rfl) (fun _ _ => rfl)
        (Function.update_of_ne e _ _) (Function.update_of_ne e _ _)

#print axioms JAt.full
#print axioms JAt.fresh
#print axioms JAt.live
#print axioms JAt.advance

end Alias29.U2752.SignerLog.HT3Walk
