import SignLogHT3WalkStore2752
import TopSeekPartner

/-!
The pair insertion after a match, in any image holding the hash and twin code
(docs/reduction/HT3FirstPassWalk2752.md, event 4).

* `pair_insert` : from the pair entry `base+136` with `PairReady`, `Space` and the list shape, one
  HASH, the store and the twin scan reach the twin exit, as an exact-endpoint `FixedSegment` of
  one block and at most `60 + 7n + 8` ordinary cycles.
* `Heap.store_inputs` : at a nonroot frame with room, `Space`, the modulus and the list shape
  hold.
* `Heap.after_cursor` : saving the scan cursor in CUR (`TopSeek.matched`) keeps the heap with
  `cur j` updated.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel

variable {im : Image} {base : Word} {r s t : MachineState} {M : Nat → Nat}
  {c st : Nat → Nat} {cur : Nat → Word} {j n m : Nat}

theorem pair_insert (hc : CodeAt im base TopHash.code) (twins : CodeAt im (base+308) TopTwins.code)
    (pc : s.pc = base+136) (ready : TopHash.PairReady s) (space : TopHash.Space s)
    (fit : Fits m) (eq : TopHash.modulus s = divisor m)
    (aligned : (TopHash.start s).toNat % 8 = 0)
    (entries : (TopHash.start s).toNat + 32*n = (TopHash.slot s).toNat)
    (slotRoom : (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES)
    (frameAligned : (s.getReg .x4).toNat % 8 = 0)
    (before : (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat) (hash : Hash) :
    ∃ u v k, FixedSegment im hash (Eq v) s 1 (60+k) ∧ k ≤ 7*n+8 ∧
      TopTwins.Exit u v n (base+308) ∧ v.pc = TopTwins.target (base+308) (s.getReg .x7) ∧
      TopHash.Saved s u (hash (hashInput (TopHash.pairState s base))) (s.getReg .x17)
        (s.getReg .x18) m := by
  obtain ⟨u, path, upc, saved⟩ := pair_saved ready hc pc space fit eq hash
  obtain ⟨lay, x7u⟩ := saved_layout saved space.nodeFrame.lo aligned entries slotRoom
    frameAligned before
  obtain ⟨v, k, path2, le, exit⟩ := then_twins path twins upc lay
  exact ⟨u, v, k, path2, le, exit, by rw [exit.pc, x7u], saved⟩

theorem Heap.store_inputs (heap : Heap r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j) :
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
  obtain ⟨slotN, startN⟩ := slot_nat_of heap ptr lo hj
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

/-- The CUR doubleword of `j` is `frame j + 24`. -/
theorem stateAddr_frame (ptr : s.getReg .x4 = frame j) :
    TopSeek.stateAddr s = frame j + BitVec.ofNat 64 24 := by
  rw [TopSeek.stateAddr, ptr]; rfl

theorem Heap.after_cursor (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 1 ≤ j) (hj : j < 412) (w : TopSeek.Write s t (TopSeek.savedWord s)) :
    Heap r t c st (Function.update cur j ((s.getReg .x16).truncate 32 |>.zeroExtend 64)) := by
  have sa := stateAddr_frame (s := s) ptr
  have fj := frame_nat (j := j) (by omega)
  have keep (q : Word) (ne : q ≠ frame j + BitVec.ofNat 64 24) : t.getMem q = s.getMem q :=
    w.keep q (by rw [sa]; exact ne)
  have neq (k : Nat) (k1 : 1 ≤ k) (k2 : k < 824) (d : Nat) (hd : d < 64)
      (ne : k ≠ j ∨ d ≠ 24) : frame k + BitVec.ofNat 64 d ≠ frame j + BitVec.ofNat 64 24 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [frame_add_nat k2 d hd, frame_add_nat (by omega) 24 (by decide)] at this
    rcases ne with ne | ne <;> omega
  have k0 (k : Nat) (k1 : 1 ≤ k) (k2 : k < 824) : t.getMem (frame k) = s.getMem (frame k) := by
    have := keep (frame k + BitVec.ofNat 64 0) (neq k k1 k2 0 (by decide) (.inr (by decide)))
    simpa using this
  refine ⟨?_, ?_, heap.bound, ?_, ?_, ?_⟩
  · intro k k1 k2; unfold listStart; rw [k0 k k1 k2]; exact heap.start k k1 k2
  · intro k k1 k2; unfold listEnd; rw [k0 k (by omega) k2]; exact heap.finish k k1 k2
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      rw [word_lo t _ 24 rfl rfl, lo32, ← sa, w.stored, TopSeek.savedWord]
      rw [(Alias29.U2752.WordMem.extractWord32_replaceWord32_other _ _).2]
      have := heap.step k k1 k2
      rw [word_lo s _ 24 rfl rfl, lo32, ← sa] at this
      exact this
    · rw [word_lo t _ 24 rfl rfl, lo32, keep _ (neq k k1 (by omega) 24 (by decide) (.inl hk)),
        ← lo32, ← word_lo s _ 24 rfl rfl]
      exact heap.step k k1 k2
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, word_hi t _ 28 24 rfl rfl, hi32, ← sa, w.stored, TopSeek.savedWord,
        (Alias29.U2752.WordMem.extractWord32_replaceWord32_same _ _).2]
    · rw [Function.update_of_ne hk, word_hi t _ 28 24 rfl rfl, hi32,
        keep _ (neq k k1 (by omega) 24 (by decide) (.inl hk)), ← hi32, ← word_hi s _ 28 24 rfl rfl]
      exact heap.cursor k k1 k2
  · intro q nw
    have ne : q ≠ frame j + BitVec.ofNat 64 24 := by
      intro e; apply nw; refine .inr (.inl ⟨j, lo, by omega, .inr ?_⟩); rw [e]; rfl
    rw [keep q ne]; exact heap.outside q nw

#print axioms pair_insert
#print axioms Heap.store_inputs
#print axioms Heap.after_cursor

end Alias29.U2752.SignerLog.HT3Walk
