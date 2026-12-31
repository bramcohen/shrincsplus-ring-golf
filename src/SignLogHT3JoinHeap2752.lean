import SignLogHT3WalkAdvance2752

/-!
The frame-restricted heap of the join phase (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design"). Finished joins hold up to `2·cap` records, so the list facts (END, count
bound, STEP, CUR) are kept only for frames `j ≤ f`; START is kept everywhere and memory outside
`Written r` is the snapshot's.

The lemmas are the first-pass store, cursor and advance lemmas with `HeapUpTo f` for `Heap`; the
written frame is at most `f`.

* `HeapUpTo.static`, `slot_nat_of'`, `store_mem'`, `HeapUpTo.after_store`, `HeapUpTo.store_inputs`,
  `HeapUpTo.after_cursor`, `HeapUpTo.after_advance`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel

variable {r s t u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word}
  {j f : Nat} {base : Word}

structure HeapUpTo (f : Nat) (r s : MachineState) (c st : Nat → Nat) (cur : Nat → Word) :
    Prop where
  start : ∀ j, 1 ≤ j → j < 824 → listStart s j = listStart r j
  finish : ∀ j, 2 ≤ j → j ≤ f → j < 824 → listEnd s j = listStart r j + 32 * c j
  bound : ∀ j, 2 ≤ j → j ≤ f → j < 824 → c j ≤ cap j
  step : ∀ j, 1 ≤ j → j ≤ f → j < 412 → TopSeek.word s (frame j) 24 = BitVec.ofNat 64 (st j)
  cursor : ∀ j, 1 ≤ j → j ≤ f → j < 412 → TopSeek.word s (frame j) 28 = cur j
  outside : ∀ q, ¬ Written r q → s.getMem q = r.getMem q

theorem HeapUpTo.static (heap : HeapUpTo f r s c st cur) (shape : Shape r M) (lo : 1 ≤ j)
    (hj : j < 824) (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    s.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
  heap.outside _ (static_unwritten shape lo hj d hd h8 h0 h24)

theorem slot_nat_of' (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) :
    (TopHash.slot s).toNat = listStart r j + 32 * c j ∧
      (TopHash.start s).toNat = listStart r j := by
  constructor
  · rw [TopHash.slot, ptr, toNat_zext32, ← heap.finish j lo hjf hj]; rfl
  · rw [TopHash.start, ptr, toNat_zext32, ← heap.start j (by omega) hj]; rfl

theorem store_mem' (heap : HeapUpTo f r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q := by
  intro q nf np nl
  obtain ⟨a, l, rr, m, p, parsed, pslot, entry⟩ := e.saved
  have gt (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, e.mem]
  obtain ⟨slotN, startN⟩ := slot_nat_of' heap ptr lo hjf hj
  have slotT : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have startT : TopHash.start t = TopHash.start s := by
    rw [TopHash.start, TopHash.start, e.frame, gt]
  have x4p : p.getReg .x4 = t.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans
    (e.frame.trans ptr)
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * c j := by
    rw [entry.out, pslot, slotT, slotN]
  have startP : TopHash.start p = TopHash.start t := by
    rw [TopHash.start, TopHash.start, x4p,
      parsed.mem _ (.inr (by rw [e.frame, ptr, frame_nat (by omega)]; omega))]
  have x16u : (u.getReg .x16).toNat = listStart r j := by
    rw [entry.scan, startP, startT, startN]
  have llo := shape.listLo j lo hj
  have ltop := shape.listTop j lo hj
  unfold listArea at nl
  obtain ⟨w, out, _, rest⟩ := e.exit.scan
  have vw : v.getMem q = w.getMem q := rest q (by rw [x4u]; exact nf)
  have wu : w.getMem q = u.getMem q := by
    rcases out with ⟨_, _, same⟩ | ⟨i, hi, _, _, _, mark⟩
    · exact same q
    · rw [mark q]
      have n1 : q ≠ u.getReg .x8 + 24 := by
        intro eq; apply nl; rw [eq, BitVec.toNat_add, x8u]
        have : (24 : Word).toNat = 24 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      have n2 : q ≠ TopTwins.slot u i + 24 := by
        intro eq; apply nl
        rw [eq, TopTwins.slot, BitVec.toNat_add, BitVec.toNat_add, x16u, BitVec.toNat_ofNat]
        have : (24 : Word).toNat = 24 := rfl
        rw [this, Nat.mod_eq_of_lt (a := 32*i) (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [if_neg n1, if_neg n2]
  have up : u.getMem q = p.getMem q := by
    apply entry.mem
    rw [pslot, slotT, slotN]
    omega
  have pt : p.getMem q = t.getMem q := by
    apply parsed.mem
    unfold portArea at np; omega
  rw [vw, wu, up, pt, gt]

theorem HeapUpTo.after_store (heap : HeapUpTo f r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) :
    HeapUpTo f r v (Function.update c j (c j + 1)) st cur := by
  have keep := store_mem' heap shape ptr lo hjf hj room e
  have llo := shape.listLo j lo hj
  have ltop := shape.listTop j lo hj
  obtain ⟨a, l, rr, m, p, parsed, pslot, entry⟩ := e.saved
  have gt (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, e.mem]
  obtain ⟨slotN, startN⟩ := slot_nat_of' heap ptr lo hjf hj
  have x4p : p.getReg .x4 = t.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans
    (e.frame.trans ptr)
  have slotT : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * c j := by
    rw [entry.out, pslot, slotT, slotN]
  have fj := frame_nat (j := j) (by omega)
  have uj : u.getMem (frame j) = s.getMem (frame j) := by
    rw [entry.mem _ (.inl (by rw [pslot, slotT, slotN, fj]; omega)),
      parsed.mem _ (.inr (by rw [fj]; omega)), gt]
  have other (k : Nat) (k1 : 1 ≤ k) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 0) :
      v.getMem (frame k + BitVec.ofNat 64 d) = s.getMem (frame k + BitVec.ofNat 64 d) := by
    have pos := frame_add_nat k2 d hd
    apply keep
    · intro eq
      have := congrArg BitVec.toNat eq
      rw [pos, fj] at this
      rcases ne with ne | ne <;> omega
    · unfold portArea; omega
    · unfold listArea; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      unfold listStart
      rw [← x4u, e.exit.start, x4u, uj]
      exact heap.start _ k1 k2
    · have h : v.getMem (frame k) = s.getMem (frame k) := by
        simpa using other k k1 k2 0 (by decide) (.inl hk)
      unfold listStart; rw [h]; exact heap.start k k1 k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self]
      unfold listEnd
      rw [← x4u, e.exit.newEnd, x8u]; ring
    · have h : v.getMem (frame k) = s.getMem (frame k) := by
        simpa using other k (by omega) k2 0 (by decide) (.inl hk)
      rw [Function.update_of_ne hk]
      unfold listEnd; rw [h]; exact heap.finish k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact heap.bound k k1 kf k2
  · intro k k1 kf k2
    rw [word_lo v _ 24 rfl rfl, lo32, other k k1 (by omega) 24 (by decide) (.inr (by decide)),
      ← lo32, ← word_lo s _ 24 rfl rfl]
    exact heap.step k k1 kf k2
  · intro k k1 kf k2
    rw [word_hi v _ 28 24 rfl rfl, hi32, other k k1 (by omega) 24 (by decide) (.inr (by decide)),
      ← hi32, ← word_hi s _ 28 24 rfl rfl]
    exact heap.cursor k k1 kf k2
  · intro q nw
    have nf : q ≠ frame j := fun eq => nw (.inr (.inl ⟨j, by omega, hj, .inl eq⟩))
    have np : ¬ portArea q := fun h => nw (.inl h)
    have nl : ¬ listArea r j q := fun h => nw (.inr (.inr ⟨j, lo, hj, h⟩))
    rw [keep q nf np nl]
    exact heap.outside q nw

theorem HeapUpTo.store_inputs (heap : HeapUpTo f r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) (room : c j < cap j) :
    TopHash.Space s ∧ Fits (M (j/2)) ∧ TopHash.modulus s = divisor (M (j/2)) ∧
    (TopHash.start s).toNat % 8 = 0 ∧
    (TopHash.start s).toNat + 32 * c j = (TopHash.slot s).toNat ∧
    (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES ∧
    (s.getReg .x4).toNat % 8 = 0 ∧
    (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat ∧
    TopHash.Span (s.getReg .x4) 64 := by
  have fj := frame_nat (j := j) (by omega)
  have llo := shape.listLo j lo hj
  have lal := shape.listAlign j lo hj
  have ltop := shape.listTop j lo hj
  obtain ⟨slotN, startN⟩ := slot_nat_of' heap ptr lo hjf hj
  have g (d : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :=
    heap.static shape (j := j) (by omega) hj d hd h8 h0 h24
  have hspan : TopHash.Span (frame j) 64 := ⟨by rw [fj]; omega,
    by rw [fj]; unfold MEMORY_BYTES; omega, by rw [fj]; omega⟩
  have parentEq : TopHash.parent s = frame (j/2) := by
    rw [TopHash.parent, ptr]
    have e := g 16 (by decide) (by decide) (by decide) (by decide)
    have p := shape.parent j lo hj
    rw [hi32] at p
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, e]; exact p
  have pf := frame_nat (j := j/2) (by omega)
  have pspan : TopHash.Span (frame (j/2)) 64 := ⟨by rw [pf]; omega,
    by rw [pf]; unfold MEMORY_BYTES; omega, by rw [pf]; omega⟩
  obtain ⟨fit, md⟩ := shape.modulus (j/2) (by omega) (by omega)
  have modEq : TopHash.modulus s = divisor (M (j/2)) := by
    rw [TopHash.modulus, parentEq]
    have e := heap.static shape (j := j/2) (by omega) (by omega) 8 (by decide) (by decide)
      (by decide) (by decide)
    rw [hi32] at md
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, e]; exact md
  refine ⟨⟨by rw [ptr]; exact hspan, by rw [parentEq]; exact pspan, ⟨?_, ?_, ?_⟩, ?_, ?_⟩,
    fit, modEq, ?_, ?_, ?_, ?_, ?_, by rw [ptr]; exact hspan⟩
  · rw [slotN]; omega
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [slotN]; omega
  · rw [ptr, slotN, fj]; omega
  · rw [parentEq, slotN, pf]; omega
  · rw [startN]; omega
  · rw [startN, slotN]
  · rw [slotN]; unfold MEMORY_BYTES; omega
  · rw [ptr, fj]; omega
  · rw [ptr, startN, fj]; omega

theorem HeapUpTo.after_cursor (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (w : TopSeek.Write s t (TopSeek.savedWord s)) :
    HeapUpTo f r t c st (Function.update cur j ((s.getReg .x16).truncate 32 |>.zeroExtend 64)) := by
  have sa := stateAddr_frame (s := s) ptr
  have keep (q : Word) (ne : q ≠ frame j + BitVec.ofNat 64 24) : t.getMem q = s.getMem q :=
    w.keep q (by rw [sa]; exact ne)
  have neq (k : Nat) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 24) : frame k + BitVec.ofNat 64 d ≠ frame j + BitVec.ofNat 64 24 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [frame_add_nat k2 d hd, frame_add_nat (by omega) 24 (by decide)] at this
    rcases ne with ne | ne <;> omega
  have k0 (k : Nat) (k2 : k < 824) : t.getMem (frame k) = s.getMem (frame k) := by
    have := keep (frame k + BitVec.ofNat 64 0) (neq k k2 0 (by decide) (.inr (by decide)))
    simpa using this
  refine ⟨?_, ?_, heap.bound, ?_, ?_, ?_⟩
  · intro k k1 k2; unfold listStart; rw [k0 k k2]; exact heap.start k k1 k2
  · intro k k1 kf k2; unfold listEnd; rw [k0 k k2]; exact heap.finish k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk
      rw [word_lo t _ 24 rfl rfl, lo32, ← sa, w.stored, TopSeek.savedWord]
      rw [(Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2]
      have := heap.step k k1 kf k2
      rw [word_lo s _ 24 rfl rfl, lo32, ← sa] at this
      exact this
    · rw [word_lo t _ 24 rfl rfl, lo32, keep _ (neq k (by omega) 24 (by decide) (.inl hk)),
        ← lo32, ← word_lo s _ 24 rfl rfl]
      exact heap.step k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_hi t _ 28 24 rfl rfl, hi32, ← sa, w.stored, TopSeek.savedWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]
    · rw [Function.update_of_ne hk, word_hi t _ 28 24 rfl rfl, hi32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← hi32, ← word_hi s _ 28 24 rfl rfl]
      exact heap.cursor k k1 kf k2
  · intro q nw
    have ne : q ≠ frame j + BitVec.ofNat 64 24 := by
      intro e; apply nw; refine .inr (.inl ⟨j, lo, by omega, .inr ?_⟩); rw [e]; rfl
    rw [keep q ne]; exact heap.outside q nw

theorem HeapUpTo.after_advance (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (x13 : s.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) (w : TopSeek.Write s t (TopSeek.incWord s)) :
    HeapUpTo f r t c (Function.update st j (st j + 1)) (Function.update cur j 0) := by
  have sa := stateAddr_frame (s := s) ptr
  have keep (q : Word) (ne : q ≠ frame j + BitVec.ofNat 64 24) : t.getMem q = s.getMem q :=
    w.keep q (by rw [sa]; exact ne)
  have neq (k : Nat) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 24) : frame k + BitVec.ofNat 64 d ≠ frame j + BitVec.ofNat 64 24 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [frame_add_nat k2 d hd, frame_add_nat (by omega) 24 (by decide)] at this
    rcases ne with ne | ne <;> omega
  have k0 (k : Nat) (k2 : k < 824) : t.getMem (frame k) = s.getMem (frame k) := by
    have := keep (frame k + BitVec.ofNat 64 0) (neq k k2 0 (by decide) (.inr (by decide)))
    simpa using this
  refine ⟨?_, ?_, heap.bound, ?_, ?_, ?_⟩
  · intro k k1 k2; unfold listStart; rw [k0 k k2]; exact heap.start k k1 k2
  · intro k k1 kf k2; unfold listEnd; rw [k0 k k2]; exact heap.finish k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_lo t _ 24 rfl rfl, lo32, ← sa, w.stored, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).1, x13]
      exact step_word _ small
    · rw [Function.update_of_ne hk, word_lo t _ 24 rfl rfl, lo32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← lo32, ← word_lo s _ 24 rfl rfl]
      exact heap.step k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_hi t _ 28 24 rfl rfl, hi32, ← sa, w.stored, TopSeek.incWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]
      rfl
    · rw [Function.update_of_ne hk, word_hi t _ 28 24 rfl rfl, hi32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← hi32, ← word_hi s _ 28 24 rfl rfl]
      exact heap.cursor k k1 kf k2
  · intro q nw
    have ne : q ≠ frame j + BitVec.ofNat 64 24 := by
      intro e; apply nw; refine .inr (.inl ⟨j, lo, by omega, .inr ?_⟩); rw [e]; rfl
    rw [keep q ne]; exact heap.outside q nw

#print axioms store_mem'
#print axioms HeapUpTo.after_store
#print axioms HeapUpTo.store_inputs
#print axioms HeapUpTo.after_cursor
#print axioms HeapUpTo.after_advance

end Alias29.U2752.SignerLog.HT3Walk
