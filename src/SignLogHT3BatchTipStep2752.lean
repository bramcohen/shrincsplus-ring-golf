import SignLogHT3BatchTipPhase2752

/-!
The full-tip step of the tip phase (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Descent design", step 2 at a tip). At the seek of a full tip `f` in mode one, the seek and
`TopBatch.finish_tip` take at most `25 + 13·cap f` steps and reach the seek of `f - 1` in mode
one; `Snap` holds again at `f - 1` against the new snapshot, with `f` now finished.

* `mem_survivors`, `mem_tips` : a survivor is a record of the complete prefix.
* `Snap.finish` : the step.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

theorem mem_survivors {xs : TopBatch.Items} {p : Nat} (h : p ∈ TopBatch.survivors xs) :
    p ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [TopBatch.survivors] at h
  | cons x rest ih =>
    obtain ⟨a, g⟩ := x
    simp only [TopBatch.survivors] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with e | e
      · simp [e]
      · exact List.mem_cons_of_mem _ (ih e)
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_tips {a n p : Nat} (h : p ∈ TopBatch.tips a n) : ∃ i, i < n ∧ p = a + 32 * i := by
  induction n generalizing a with
  | zero => simp [TopBatch.tips] at h
  | succ n ih =>
    simp only [TopBatch.tips] at h
    rcases List.mem_cons.mp h with e | e
    · exact ⟨0, by omega, by omega⟩
    · obtain ⟨i, hi, eq⟩ := ih e
      exact ⟨i+1, by omega, by omega⟩

theorem survivor_slot {t : MachineState} {a n p : Nat}
    (h : p ∈ TopBatch.survivors (TopBatch.tipItems t a n)) : ∃ i, i < n ∧ p = a + 32 * i := by
  have m := mem_survivors h
  simp only [TopBatch.tipItems, List.map_map] at m
  have e : (Prod.fst ∘ fun ptr => (ptr, TopBatch.read t (ptr + 28))) = id := rfl
  rw [e, List.map_id] at m
  exact mem_tips m

theorem keptRegs {i : Reg} (hi : i ∈ kept) :
    i ∉ TopSeek.scratch ∧ i ∉ [.x4, .x7, .x8, .x9, .x13, .x14, .x15] := by
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem Snap.finish (seek : CodeAt im b TopSeek.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (h : Snap b r M f c st cur q s) (lo : 412 ≤ f) (full : c f = cap f) :
    ∃ u n, Steps im s n n u ∧ n ≤ 25 + 13 * cap f ∧ Snap b r M (f-1) c st cur u u := by
  have hf := h.hi
  obtain ⟨t, u, n, run, keep, hn, fin⟩ :=
    finish_full_tip seek batch h.heap h.shape h.top lo hf h.pc h.ptr h.x6 h.mode full
      (h.outW f (by omega) hf)
  have fN := frame_nat (j := f) (by omega)
  have lf := h.above f (by omega) hf
  have alf := h.shape.listAlign f (by omega) hf
  have tpf := h.top f (by omega) hf
  have gt (z : Word) : t.getMem z = s.getMem z := by simp only [MachineState.getMem, keep.mem]
  -- memory and reads of `u` against `s`
  have memU (z : Word) (h1 : z.toNat + 8 ≤ 0x92000 + 64*f + 44 ∨ 0x92000 + 64*f + 56 ≤ z.toNat)
      (h2 : z.toNat + 8 ≤ outStart q f ∨ outStart q f + 4 * c f ≤ z.toNat) :
      u.getMem z = s.getMem z := by
    rw [← gt z]; exact fin.mem z (by rw [fN]; exact h1) h2
  have readU (x : Nat) (v4 : x % 4 = 0) (v24 : x + 4 ≤ 2^24) (n44 : x ≠ 0x92000 + 64*f + 44)
      (n52 : x ≠ 0x92000 + 64*f + 52) (no : x < outStart q f ∨ outStart q f + 4 * c f ≤ x) :
      TopBatch.read u x = TopBatch.read s x := by
    rw [← TopBatch.read_congr keep.mem x]
    exact fin.words x ⟨v4, v24⟩ (by rw [fN]; exact n44) (by rw [fN]; exact n52) no
  have dlo : 0xc0000 ≤ outStart q f := by unfold outStart; omega
  have frameDw (j : Nat) (hj : j < 824) (d : Nat) (hd : d < 64) (jd : j ≠ f ∨ d ≤ 32) :
      u.getMem (frame j + BitVec.ofNat 64 d) = s.getMem (frame j + BitVec.ofNat 64 d) := by
    have e := frame_add_nat hj d hd
    apply memU <;> rw [e]
    · rcases Nat.lt_trichotomy j f with x | x | x
      · left; omega
      · rcases jd with y | y
        · exact absurd x y
        · left; omega
      · right; omega
    · left; omega
  have frame0 (j : Nat) (hj : j < 824) : u.getMem (frame j) = s.getMem (frame j) := by
    have := frameDw j hj 0 (by decide) (.inr (by decide))
    simpa using this
  have lsU (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : listStart u j = listStart q j := by
    rw [← h.heap.start j j1 hj]; unfold listStart; rw [frame0 j hj]
  have leU (j : Nat) (hj : j < 824) : listEnd u j = listEnd s j := by
    unfold listEnd; rw [frame0 j hj]
  have osU (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : outStart u j = outStart q j := by
    unfold outStart; rw [lsU j j1 hj]
  have staticU (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) (d : Nat) (hd : d < 64) (h8 : d % 8 = 0)
      (h0 : d ≠ 0) (h24 : d ≠ 24) (jd : j ≠ f ∨ d ≤ 32) :
      u.getMem (frame j + BitVec.ofNat 64 d) = q.getMem (frame j + BitVec.ofNat 64 d) :=
    (frameDw j hj d hd jd).trans (h.heap.static h.shape j1 hj d hd h8 h0 h24)
  -- the shape against the new snapshot
  have shapeU : Shape u M := by
    have sh := h.shape
    refine ⟨fun j a b => (lsU j (by omega) b) ▸ sh.listLo j a b,
      fun j a b => (lsU j (by omega) b) ▸ sh.listAlign j a b,
      fun j a b => (lsU j (by omega) b) ▸ sh.listTop j a b,
      fun j k a b c' => by
        rw [lsU j (by omega) (by omega), lsU k (by omega) c']; exact sh.apart j k a b c',
      fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_⟩
    · have e : lo32 u (frame j + 8) = lo32 q (frame j + 8) := by
        unfold lo32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl, staticU j (by omega) b 8 (by decide) (by decide) (by decide) (by decide)
          (.inr (by decide))]
      rw [e, lsU j (by omega) b]; exact sh.limit j a b
    · have e : lo32 u (frame j + 16) = lo32 q (frame j + 16) := by
        unfold lo32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl, staticU j a b 16 (by decide) (by decide) (by decide) (by decide)
          (.inr (by decide))]
      rw [e]; exact sh.left j a b
    · have e : hi32 u (frame j + 16) = hi32 q (frame j + 16) := by
        unfold hi32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl, staticU j (by omega) b 16 (by decide) (by decide) (by decide) (by decide)
          (.inr (by decide))]
      rw [e]; exact sh.parent j a b
    · have e : hi32 u (frame j + 8) = hi32 q (frame j + 8) := by
        unfold hi32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl, staticU j a (by omega) 8 (by decide) (by decide) (by decide) (by decide)
          (.inr (by decide))]
      rw [e]; exact sh.modulus j a b
    · have e : lo32 u (frame j + 40) = lo32 q (frame j + 40) := by
        by_cases jf : j = f
        · subst jf
          rw [← (show lo32 s (frame j + 40) = lo32 q (frame j + 40) by
            unfold lo32; rw [show (frame j + 40 : Word) = frame j + BitVec.ofNat 64 40 from rfl, h.heap.static h.shape (by omega) b 40 (by decide) (by decide)
              (by decide) (by decide)])]
          apply BitVec.eq_of_toNat_eq
          have ru := read_frame u b 40 (by decide)
          have rs := read_frame s b 40 (by decide)
          rw [word_lo u _ 40 rfl rfl] at ru
          rw [word_lo s _ 40 rfl rfl] at rs
          show (lo32 u (frame j + BitVec.ofNat 64 40)).toNat = (lo32 s (frame j + BitVec.ofNat 64 40)).toNat
          rw [← ru, ← rs, fN]
          exact readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
        · unfold lo32; rw [show (frame j + 40 : Word) = frame j + BitVec.ofNat 64 40 from rfl, staticU j (by omega) b 40 (by decide) (by decide) (by decide)
            (by decide) (.inl jf)]
      rw [e]; exact sh.nodes j a b
  -- the heap against the new snapshot
  have heapU : Heap u u c st cur := by
    refine ⟨fun _ _ _ => rfl, fun j a b => ?_, h.heap.bound, fun j a b => ?_, fun j a b => ?_,
      fun _ _ => rfl⟩
    · rw [leU j b, h.heap.finish j a b, lsU j (by omega) b]
    · have e : alignToDword (BitVec.ofNat 64 24) = BitVec.ofNat 64 24 := by decide
      have := h.heap.step j a b
      simp only [TopSeek.word, e] at this ⊢
      rw [frameDw j (by omega) 24 (by decide) (.inl (by omega))]; exact this
    · have e : alignToDword (BitVec.ofNat 64 28) = BitVec.ofNat 64 24 := by decide
      have := h.heap.cursor j a b
      simp only [TopSeek.word, e] at this ⊢
      rw [frameDw j (by omega) 24 (by decide) (.inl (by omega))]; exact this
  -- registers
  have tx6 : t.getReg .x6 = frame 1 := (keep.regs .x6 (by decide)).trans h.x6
  have wf : TopBatch.w ((frame f).toNat - 64) = frame (f-1) := by
    rw [fN, frame]; congr 1; omega
  have ne : ¬ TopBatch.w ((frame f).toNat - 64) = t.getReg .x6 := by
    rw [wf, tx6]; exact frame_ne_one (by omega) (by omega)
  have regU (i : Reg) (h1 : i ∉ TopSeek.scratch) (h2 : i ∉ [.x4, .x7, .x8, .x9, .x13, .x14, .x15]) :
      u.getReg i = s.getReg i := (fin.regs i h2).trans (keep.regs i h1)
  have upc : u.pc = b := by rw [fin.pc, if_neg ne, seek_loc]
  have umode : u.getReg .x7 = 1 := by rw [fin.mode, if_neg ne]
  have uptr : u.getReg .x4 = frame (f-1) := by rw [fin.cursor, wf]
  have cost : n ≤ 21 + 13 * cap f := by
    rw [hn]; unfold TopBatch.tipCost TopBatch.endCost
    have := TopBatch.survivors_length (TopBatch.tipItems t (listStart q f) (c f))
    rw [TopBatch.item_count] at this
    split_ifs <;> omega
  refine ⟨u, 4 + n, run, by omega, ⟨upc, umode, uptr, by omega, by omega, heapU, shapeU,
    fun j k a b' c' => ?_, fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_, fun j a b' => ?_,
    fun j a b' => ?_, ?_, ?_, (regU .x6 (by decide) (by decide)).trans h.x6,
    fun i hi => ?_, fun j a b' => (lsU j a b').trans (h.start j a b'), ?_⟩⟩
  · rw [lsU j (by omega) (by omega), lsU k (by omega) c']; exact h.apart j k a b' c'
  · rw [lsU j (by omega) b']; exact h.top j a b'
  · rw [lsU j (by omega) b']; exact h.above j a b'
  · have aj := h.shape.listAlign j a b'
    rw [osU j (by omega) b', frame_nat (by omega), ← h.outW j a b', frame_nat (by omega)]
    exact readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  · have hj : j < 824 := by omega
    rw [osU j (by omega) hj, frame_nat (by omega)]
    have fr := h.fresh j a (by omega)
    rw [frame_nat (by omega)] at fr
    rw [readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega)),
      readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))]
    exact fr
  · rcases Nat.lt_or_ge f j with fj | fj
    · -- an earlier finished frame
      have d0 := h.done j fj b'
      have lj := h.above j (by omega) b'
      have aj := h.shape.listAlign j (by omega) b'
      have tj := h.top j (by omega) b'
      have ap := h.apart f j (by omega) fj b'
      have jN := frame_nat (j := j) (by omega)
      have d1 : Done u s j (cap j) := by
        obtain ⟨ys, len, used, data, slots⟩ := d0.out
        refine ⟨?_, ys, len, ?_, ?_, ?_⟩
        · rw [lsU j (by omega) b']; exact d0.complete
        · rw [osU j (by omega) b']; exact used
        · rw [osU j (by omega) b']; exact data
        · rw [lsU j (by omega) b']; exact slots
      apply d1.transport
      intro x hx
      rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
      · rw [jN]; exact readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
      · rw [jN]; exact readU _ (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
      · rw [osU j (by omega) b']; unfold outStart
        exact readU _ (by omega) (by omega) (by omega) (by omega) (.inr (by unfold outStart; omega))
    · -- the frame just finished
      have jf : j = f := by omega
      subst jf
      refine ⟨?_, TopBatch.survivors (TopBatch.tipItems t (listStart q j) (c j)), ?_, ?_, ?_, ?_⟩
      · rw [lsU j (by omega) b', ← full]; exact fin.complete
      · have := TopBatch.survivors_length (TopBatch.tipItems t (listStart q j) (c j))
        rw [TopBatch.item_count] at this; omega
      · rw [osU j (by omega) b']; exact fin.used
      · rw [osU j (by omega) b']; exact fin.data
      · intro p hp
        rw [lsU j (by omega) b', ← full]
        obtain ⟨i, hi, e⟩ := survivor_slot hp
        exact ⟨i, by omega, e⟩
  · -- records
    intro j a b' p hp k hk
    have hj : j < 824 := by omega
    have ls (i : Nat) (hi : i < 824) : listStart u i = listStart s i := by
      unfold listStart; rw [frame0 i hi]
    have inl (i : Nat) (hi : i < 824) (x : Word) : InList u i x ↔ InList s i x := by
      unfold InList; rw [ls i hi, leU i hi]
    rw [inl j hj] at hp
    have r0 := h.records j a b' p hp k hk
    rw [inl (2*j+k) (by omega)]
    obtain ⟨i, eq, room⟩ := hp
    have fin' := h.heap.finish j a hj
    have bnd := h.heap.bound j a hj
    have st' := h.heap.start j (by omega) hj
    have ap := h.apart j f a (by omega) hf
    have lj := h.above j a hj
    have e : (p + 16).toNat = p.toNat + 16 := by
      rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl]; unfold listEnd at room
      have := (extractWord32 (s.getMem (frame j)) 1).isLt
      omega
    rw [memU (p+16) (.inr (by unfold listEnd at room; omega)) (.inl (by
      unfold listEnd at room fin'; unfold outStart; omega))]
    exact r0
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.ports
    exact ⟨(regU .x5 (by decide) (by decide)).trans a1, (regU .x10 (by decide) (by decide)).trans a2,
      (regU .x11 (by decide) (by decide)).trans a3, (regU .x12 (by decide) (by decide)).trans a4,
      (regU .x27 (by decide) (by decide)).trans a5⟩
  · obtain ⟨k1, k2⟩ := keptRegs hi
    rw [regU i k1 k2]; exact h.regs i hi
  · rw [← h.link]
    apply memU
    · right; simp; omega
    · left; simp; omega

#print axioms Snap.finish

end Alias29.U2752.SignerLog.HT3Walk
