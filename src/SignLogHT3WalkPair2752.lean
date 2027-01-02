import SignLogHT3WalkHeap2752
import TopSeekPartner

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {r s t u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word}
  {j f : Nat} {a : BitVec 256} {l rr : Word} {m : Nat} {base : Word}

structure Store (s t u v : MachineState) (n : Nat) (base : Word) : Prop where
  mem : t.mem = s.mem
  frame : t.getReg .x4 = s.getReg .x4
  saved : ∃ a l rr m, TopHash.Saved t u a l rr m
  exit : TopTwins.Exit u v n base

theorem slot_nat_of' (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) :
    (TopHash.slot s).toNat = listStart r j + 32 * c j ∧
      (TopHash.start s).toNat = listStart r j :=
  ⟨by rw [TopHash.slot, ptr, toNat_zext32, ← heap.finish j lo hjf hj]; rfl,
   by rw [TopHash.start, ptr, toNat_zext32, ← heap.start j (by omega) hj]; rfl⟩

theorem slot_nat_of (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hj : j < 824) :
    (TopHash.slot s).toNat = listStart r j + 32 * c j ∧
      (TopHash.start s).toNat = listStart r j :=
  slot_nat_of' heap.toUpTo ptr lo (by omega) hj

theorem store_mem_tree {n : Nat} (ptr : s.getReg .x4 = frame j)
    (hj : j < 824) (room : n < cap j) (e : Store s t u v n base)
    (slotN : (TopHash.slot s).toNat = listStart r j + 32 * n)
    (startN : (TopHash.start s).toNat = listStart r j)
    (llo : 0x9ee00 ≤ listStart r j)
    (ltop : listStart r j + 32 * cap j ≤ 0xff6000) :
    ∀ q, q ≠ frame j → (¬ portArea q ∨ q = 0x2008) → ¬ listArea r j q → v.getMem q = s.getMem q := by
  intro q nf np nl
  obtain ⟨a, l, rr, m, p, parsed, pslot, entry⟩ := e.saved
  have gt (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, e.mem]
  have slotT : TopHash.slot t = TopHash.slot s := by rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have startT : TopHash.start t = TopHash.start s := by rw [TopHash.start, TopHash.start, e.frame, gt]
  have x4p : p.getReg .x4 = t.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans (e.frame.trans ptr)
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * n := by rw [entry.out, pslot, slotT, slotN]
  have startP : TopHash.start p = TopHash.start t := by
    rw [TopHash.start, TopHash.start, x4p,
      parsed.mem _ (.inr (by rw [e.frame, ptr, frame_nat (by omega)]; omega))]
  have x16u : (u.getReg .x16).toNat = listStart r j := by rw [entry.scan, startP, startT, startN]
  unfold listArea at nl
  obtain ⟨w, out, _, rest⟩ := e.exit.scan
  have vw : v.getMem q = w.getMem q := rest q (by rw [x4u]; exact nf)
  have wu : w.getMem q = u.getMem q := by
    rcases out with ⟨_, _, same⟩ | ⟨i, hi, _, _, _, mark⟩
    · exact same q
    · rw [mark q]
      have h24 : (24 : Word).toNat = 24 := rfl
      have n1 : q ≠ u.getReg .x8 + 24 := fun eq => nl <| by
        rw [eq, BitVec.toNat_add, x8u, h24, Nat.mod_eq_of_lt (by omega)]; omega
      have n2 : q ≠ TopTwins.slot u i + 24 := fun eq => nl <| by
        rw [eq, TopTwins.slot, BitVec.toNat_add, BitVec.toNat_add, x16u, BitVec.toNat_ofNat, h24,
          Nat.mod_eq_of_lt (a := 32*i) (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [if_neg n1, if_neg n2]
  have up : u.getMem q = p.getMem q := entry.mem _ (by rw [pslot, slotT, slotN]; omega)
  have pt : p.getMem q = t.getMem q := by
    rcases np with np | rfl
    · exact parsed.mem _ (by unfold portArea at np; omega)
    · exact parsed.tree
  rw [vw, wu, up, pt, gt]

theorem store_mem_at {n : Nat} (ptr : s.getReg .x4 = frame j)
    (hj : j < 824) (room : n < cap j) (e : Store s t u v n base)
    (slotN : (TopHash.slot s).toNat = listStart r j + 32 * n)
    (startN : (TopHash.start s).toNat = listStart r j)
    (llo : 0x9ee00 ≤ listStart r j)
    (ltop : listStart r j + 32 * cap j ≤ 0xff6000) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q :=
  fun q ne np nl => store_mem_tree ptr hj room e slotN startN llo ltop q ne (.inl np) nl

theorem store_mem' (heap : HeapUpTo f r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hjf : j ≤ f) (hj : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q := by
  obtain ⟨slotN, startN⟩ := slot_nat_of' heap ptr lo hjf hj
  exact store_mem_at ptr hj room e slotN startN (shape.listLo j lo hj) (shape.listTop j lo hj)

theorem store_mem (heap : Heap r s c st cur) (shape : Shape r M) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j) (e : Store s t u v (c j) base) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q :=
  store_mem' heap.toUpTo shape ptr lo (by omega) hj room e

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
  have x4u : u.getReg .x4 = frame j :=
    ((entry.kept .x4 (by decide)).trans (parsed.regs .x4 (by decide))).trans (e.frame.trans ptr)
  have slotT : TopHash.slot t = TopHash.slot s := by rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * c j := by rw [entry.out, pslot, slotT, slotN]
  have fj := frame_nat (j := j) (by omega)
  have uj : u.getMem (frame j) = s.getMem (frame j) := by
    rw [entry.mem _ (.inl (by rw [pslot, slotT, slotN, fj]; omega)),
      parsed.mem _ (.inr (by rw [fj]; omega)), gt]
  have other (k : Nat) (k1 : 1 ≤ k) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 0) :
      v.getMem (frame k + BitVec.ofNat 64 d) = s.getMem (frame k + BitVec.ofNat 64 d) := by
    have pos := frame_add_nat k2 d hd
    refine keep _ (fun eq => ?_) (by unfold portArea; omega) (by unfold listArea; omega)
    have := congrArg BitVec.toNat eq
    rw [pos, fj] at this; rcases ne with ne | ne <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk; unfold listStart; rw [← x4u, e.exit.start, x4u, uj]; exact heap.start _ k1 k2
    · unfold listStart; rw [show v.getMem (frame k) = s.getMem (frame k) by
        simpa using other k k1 k2 0 (by decide) (.inl hk)]
      exact heap.start k k1 k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; unfold listEnd; rw [← x4u, e.exit.newEnd, x8u]; ring
    · rw [Function.update_of_ne hk]; unfold listEnd
      rw [show v.getMem (frame k) = s.getMem (frame k) by
        simpa using other k (by omega) k2 0 (by decide) (.inl hk)]
      exact heap.finish k k1 kf k2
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
    rw [keep q (fun eq => nw (.inr (.inl ⟨j, by omega, hj, .inl eq⟩)))
      (fun h => nw (.inl h)) (fun h => nw (.inr (.inr ⟨j, lo, hj, h⟩)))]
    exact heap.outside q nw

theorem Heap.after_store (heap : Heap r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) :
    Heap r v (Function.update c j (c j + 1)) st cur :=
  (heap.toUpTo.after_store shape ptr lo (by omega) hj room e).toHeap
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.JoinLabel
variable {im : Image} {base : Word} {r s t : MachineState} {M : Nat → Nat}
  {c st : Nat → Nat} {cur : Nat → Word} {j f n m : Nat}

theorem pair_insert (hc : CodeAt im base TopHash.code) (twins : CodeAt im (base+308) TopTwins.code)
    (pc : s.pc = base+136) (ready : TopHash.PairReady s) (space : TopHash.Space s)
    (fit : Fits m) (eq : TopHash.modulus s = divisor m)
    (aligned : (TopHash.start s).toNat % 8 = 0)
    (entries : (TopHash.start s).toNat + 32*n = (TopHash.slot s).toNat)
    (slotRoom : (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES)
    (frameAligned : (s.getReg .x4).toNat % 8 = 0)
    (before : (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat) (hash : Hash) :
    ∃ u v k, LiveSegment im hash (Eq v) s 1 (60+k) ∧ k ≤ 7*n+8 ∧
      TopTwins.Exit u v n (base+308) ∧ v.pc = TopTwins.target (base+308) (s.getReg .x7) ∧
      TopHash.Saved s u (hash (hashInput (TopHash.pairState s base))) (s.getReg .x17)
        (s.getReg .x18) m := by
  obtain ⟨u, path, upc, saved⟩ := pair_saved ready hc pc space fit eq hash
  obtain ⟨lay, x7u⟩ := saved_layout saved space.nodeFrame.lo aligned entries slotRoom
    frameAligned before
  obtain ⟨v, k, path2, le, exit⟩ := then_twins path twins upc lay
  exact ⟨u, v, k, path2, le, exit, by rw [exit.pc, x7u], saved⟩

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

theorem Heap.store_inputs (heap : Heap r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j) :
    TopHash.Space s ∧ Fits (M (j/2)) ∧ TopHash.modulus s = divisor (M (j/2)) ∧
    (TopHash.start s).toNat % 8 = 0 ∧
    (TopHash.start s).toNat + 32 * c j = (TopHash.slot s).toNat ∧
    (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES ∧
    (s.getReg .x4).toNat % 8 = 0 ∧
    (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat ∧
    TopHash.Span (s.getReg .x4) 64 :=
  heap.toUpTo.store_inputs shape ptr lo (by omega) hj room

theorem stateAddr_frame (ptr : s.getReg .x4 = frame j) :
    TopSeek.stateAddr s = frame j + BitVec.ofNat 64 24 := by
  rw [TopSeek.stateAddr, ptr]; rfl

theorem HeapUpTo.after_state_write {val : Word} {st' : Nat → Nat} {cur' : Nat → Word}
    (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (w : TopSeek.Write s t val)
    (hst : ∀ k, k ≤ f → (k = j → (extractWord32 val 0).zeroExtend 64 = BitVec.ofNat 64 (st' j)) ∧
      (k ≠ j → st' k = st k))
    (hcur : ∀ k, k ≤ f → (k = j → (extractWord32 val 1).zeroExtend 64 = cur' j) ∧
      (k ≠ j → cur' k = cur k)) :
    HeapUpTo f r t c st' cur' := by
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
    simpa using keep (frame k + BitVec.ofNat 64 0) (neq k k2 0 (by decide) (.inr (by decide)))
  refine ⟨fun k k1 k2 => by unfold listStart; rw [k0 k k2]; exact heap.start k k1 k2,
    fun k k1 kf k2 => by unfold listEnd; rw [k0 k k2]; exact heap.finish k k1 kf k2,
    heap.bound, ?_, ?_, ?_⟩
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk; rw [word_lo t _ 24 rfl rfl, lo32, ← sa, w.stored]; exact (hst k kf).1 rfl
    · rw [(hst k kf).2 hk, word_lo t _ 24 rfl rfl, lo32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← lo32, ← word_lo s _ 24 rfl rfl]
      exact heap.step k k1 kf k2
  · intro k k1 kf k2
    by_cases hk : k = j
    · subst hk; rw [word_hi t _ 28 24 rfl rfl, hi32, ← sa, w.stored]; exact (hcur k kf).1 rfl
    · rw [(hcur k kf).2 hk, word_hi t _ 28 24 rfl rfl, hi32,
        keep _ (neq k (by omega) 24 (by decide) (.inl hk)), ← hi32, ← word_hi s _ 28 24 rfl rfl]
      exact heap.cursor k k1 kf k2
  · intro q nw
    rw [keep q (fun e => nw (.inr (.inl ⟨j, lo, by omega, .inr (by rw [e]; rfl)⟩)))]
    exact heap.outside q nw

theorem HeapUpTo.after_cursor (heap : HeapUpTo f r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (w : TopSeek.Write s t (TopSeek.savedWord s)) :
    HeapUpTo f r t c st (Function.update cur j ((s.getReg .x16).truncate 32 |>.zeroExtend 64)) := by
  have sa := stateAddr_frame (s := s) ptr
  refine heap.after_state_write ptr lo hj w (fun k kf => ⟨fun hk => ?_, fun _ => rfl⟩)
    (fun k _ => ⟨fun hk => ?_, fun hk => Function.update_of_ne hk _ _⟩)
  · subst hk
    rw [TopSeek.savedWord, (Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2]
    have := heap.step k lo kf hj
    rwa [word_lo s _ 24 rfl rfl, lo32, ← sa] at this
  · subst hk
    rw [Function.update_self, TopSeek.savedWord,
      (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]

theorem Heap.after_cursor (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (w : TopSeek.Write s t (TopSeek.savedWord s)) :
    Heap r t c st (Function.update cur j ((s.getReg .x16).truncate 32 |>.zeroExtend 64)) :=
  (heap.toUpTo.after_cursor ptr lo hj w).toHeap
end
#print axioms pair_insert
#print axioms Heap.store_inputs
#print axioms Heap.after_cursor
end Alias29.U2752.SignerLog.HT3Walk
