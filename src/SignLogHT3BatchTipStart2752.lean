import SignLogHT3BatchTipPhase2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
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
    ·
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
    ·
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
  ·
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {im : Image} {b : Word} {r : MachineState} {M : Nat → Nat}
variable {st : Nat → Nat} {cur : Nat → Word}

def tipSet (f : Nat) : Finset Nat := Finset.Ico 412 (f+1)
def tipBlocks (f : Nat) (c : Nat → Nat) : Nat := ∑ j ∈ tipSet f, (cap j - c j)
def tipPrice (f : Nat) (c : Nat → Nat) : Nat := ∑ j ∈ tipSet f, (recLeft (cap j) (c j) + 90)

theorem tipSet_succ {f : Nat} (lo : 412 ≤ f + 1) (g : Nat → Nat) :
    ∑ j ∈ tipSet (f+1), g j = (∑ j ∈ tipSet f, g j) + g (f+1) := by
  unfold tipSet; exact Finset.sum_Ico_succ_top lo g

theorem cap_tip {j : Nat} (hj : 412 ≤ j) : cap j = 5 := by
  unfold cap; split_ifs <;> omega

theorem tipSet_411 (g : Nat → Nat) : ∑ j ∈ tipSet 411, g j = 0 := by
  unfold tipSet; simp

theorem Snap.tips (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code) (hash : Hash)
    (post : MachineState → Prop) (B K : Nat) (c₀ : Nat → Nat)
    (cont : ∀ c q u, Snap b r M 411 c st cur q u → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, 411 < j → j < 824 → c j = cap j) → FixedSegment im hash post u B K) :
    ∀ f c q s, Snap b r M f c st cur q s → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, f < j → j < 824 → c j = cap j) →
      FixedSegment im hash post s (tipBlocks f c + B) (tipPrice f c + K) := by
  intro f
  induction f with
  | zero => intro c q s h; exact absurd h.lo (by omega)
  | succ f ihf =>
    intro c q s h hc hfull
    by_cases base : f + 1 = 411
    · have h' := h; rw [base] at h'
      unfold tipBlocks tipPrice; rw [base, tipSet_411, tipSet_411]
      simpa using cont c q s h' hc (fun j a b' => hfull j (by omega) b')
    have lo : 412 ≤ f + 1 := by have := h.lo; omega
    have mem : f + 1 ∈ tipSet (f+1) := by unfold tipSet; exact Finset.mem_Ico.mpr ⟨lo, by omega⟩
    suffices key : ∀ d c q s, cap (f+1) - c (f+1) = d → Snap b r M (f+1) c st cur q s →
        (∀ j, j < 412 → c j = c₀ j) → (∀ j, f + 1 < j → j < 824 → c j = cap j) →
        FixedSegment im hash post s (tipBlocks (f+1) c + B) (tipPrice (f+1) c + K) from
      key _ c q s rfl h hc hfull
    intro d
    induction d with
    | zero =>
      intro c q s hd h hc hfull
      have full : c (f+1) = cap (f+1) := by
        have := h.heap.bound (f+1) (by omega) h.hi; omega
      obtain ⟨u, n, run, hn, h'⟩ := h.finish seek batch lo full
      rw [Nat.add_sub_cancel] at h'
      have tail := ihf c u u h' hc (fun j a b' => by
        by_cases e : j = f + 1
        · rw [e]; exact full
        · exact hfull j (by omega) b')
      have e1 := tipSet_succ lo (fun j => cap j - c j)
      have e2 := tipSet_succ lo (fun j => recLeft (cap j) (c j) + 90)
      have c5 : cap (f+1) = 5 := cap_tip lo
      unfold tipBlocks tipPrice at tail ⊢
      rw [e1, e2]
      exact (FixedSegment.steps run tail).weaken (by omega) (by omega)
    | succ d ihd =>
      intro c q s hd h hc hfull
      have room : c (f+1) < cap (f+1) := by omega
      obtain ⟨v, o, seg, ho, h'⟩ := h.insert seek tips twins lo room hash
      have tail := ihd _ q v (by rw [Function.update_self]; omega) h'
        (fun j hj => by rw [Function.update_of_ne (by omega)]; exact hc j hj)
        (fun j a b' => by rw [Function.update_of_ne (by omega)]; exact hfull j a b')
      have e1 := sum_update' (tipSet (f+1)) (fun i x => cap i - x) c mem (c (f+1) + 1)
      have e2 := sum_update' (tipSet (f+1)) (fun i x => recLeft (cap i) x + 90) c mem (c (f+1) + 1)
      have r1 : recLeft (cap (f+1)) (c (f+1)) = recLeft (cap (f+1)) (c (f+1) + 1) + recCost (c (f+1)) := by
        unfold recLeft; rw [recSum_succ]; have := recSum_mono (Nat.succ_le_of_lt room)
        rw [recSum_succ] at this; omega
      unfold tipBlocks tipPrice at tail ⊢
      unfold recCost at r1
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
end
section
open RiscvZkvm.Rv64
variable {b : Word} {r v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem read_static (heap : Heap r v c st cur) (shape : Shape r M) {j : Nat} (lo : 1 ≤ j)
    (hj : j < 824) (d e : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24)
    (he : e < 8) :
    TopBatch.read v ((frame j).toNat + d + e) = TopBatch.read r ((frame j).toNat + d + e) := by
  apply read_of_word
  have a : alignToDword (TopBatch.w ((frame j).toNat + d + e)) = frame j + BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [align_nat (by rw [frame_nat (by omega)]; omega), frame_add_nat hj d hd, frame_nat (by omega)]
    omega
  rw [a]; exact heap.static shape lo hj d hd h8 h0 h24

theorem Snap.of_start {cur₀ : Nat → Word} (h : Start b r M c st cur₀ v) (root : r.getReg .x6 = frame 1)
    (ports : TopHash.Ports r) (outs : Outs r) (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j)
    (free : ¬ Written r 0xb2000) :
    ∃ cur, Snap b r M 823 c st cur v v ∧ JoinsOk r c st cur ∧ ∀ j, 2 ≤ j → cur j = cur₀ j := by
  obtain ⟨cur, heap, jo, ag⟩ := h.heap
  have sh := h.shape
  have ls (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : listStart v j = listStart r j := heap.start j j1 hj
  have os (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : outStart v j = outStart r j := by
    unfold outStart; rw [ls j j1 hj]
  have st' (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) (d : Nat) (hd : d < 64) (h8 : d % 8 = 0)
      (h0 : d ≠ 0) (h24 : d ≠ 24) :
      v.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
    heap.static sh j1 hj d hd h8 h0 h24
  have shapeV : Shape v M := by
    refine ⟨fun j a b => (ls j (by omega) b) ▸ sh.listLo j a b,
      fun j a b => (ls j (by omega) b) ▸ sh.listAlign j a b,
      fun j a b => (ls j (by omega) b) ▸ sh.listTop j a b,
      fun j k a b c' => by
        rw [ls j (by omega) (by omega), ls k (by omega) c']; exact sh.apart j k a b c',
      fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_⟩
    · have e : lo32 v (frame j + 8) = lo32 r (frame j + 8) := by
        unfold lo32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl,
          st' j (by omega) b 8 (by decide) (by decide) (by decide) (by decide)]
      rw [e, ls j (by omega) b]; exact sh.limit j a b
    · have e : lo32 v (frame j + 16) = lo32 r (frame j + 16) := by
        unfold lo32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl,
          st' j a b 16 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.left j a b
    · have e : hi32 v (frame j + 16) = hi32 r (frame j + 16) := by
        unfold hi32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl,
          st' j (by omega) b 16 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.parent j a b
    · have e : hi32 v (frame j + 8) = hi32 r (frame j + 8) := by
        unfold hi32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl,
          st' j a (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.modulus j a b
    · have e : lo32 v (frame j + 40) = lo32 r (frame j + 40) := by
        unfold lo32; rw [show (frame j + 40 : Word) = frame j + BitVec.ofNat 64 40 from rfl,
          st' j (by omega) b 40 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.nodes j a b
  have heapV : Heap v v c st cur :=
    ⟨fun _ _ _ => rfl, fun j a b => by rw [heap.finish j a b, ls j (by omega) b], heap.bound,
      heap.step, heap.cursor, fun _ _ => rfl⟩
  have k (i : Reg) (hi : i ∈ kept) : v.getReg i = r.getReg i := h.regs i hi
  obtain ⟨a1, a2, a3, a4, a5⟩ := ports
  refine ⟨cur, ⟨h.pc, h.mode, h.ptr, by omega, by omega, heapV, shapeV, fun j k' a b c' => ?_,
    fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => by omega,
    h.records, ⟨(k .x5 (by simp [kept])).trans a1, (k .x10 (by simp [kept])).trans a2,
      (k .x11 (by simp [kept])).trans a3, (k .x12 (by simp [kept])).trans a4,
      (k .x27 (by simp [kept])).trans a5⟩, (k .x6 (by simp [kept])).trans root, h.regs, ls,
    heap.outside _ free⟩, jo, ag⟩
  · rw [ls j (by omega) (by omega), ls k' (by omega) c']; exact outs.apart j k' a b c'
  · rw [ls j (by omega) b]; exact outs.top j a b
  · rw [ls j (by omega) b]; exact above j a b
  · have := read_static heap sh (by omega) b 48 0 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    rw [Nat.add_zero] at this
    rw [this, os j (by omega) b]; exact outs.out j a b
  · have hj : j < 824 := by omega
    have r52 := read_static heap sh (by omega) hj 48 4 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r56 := read_static heap sh (by omega) hj 56 0 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [Nat.add_zero] at r56
    rw [show (frame j).toNat + 52 = (frame j).toNat + 48 + 4 by omega, r52, r56, os j (by omega) hj,
      show (frame j).toNat + 48 + 4 = (frame j).toNat + 52 by omega]
    exact ⟨outs.used j a hj, outs.stop j a hj⟩
end
#print axioms Snap.of_start
end Alias29.U2752.SignerLog.HT3Walk
