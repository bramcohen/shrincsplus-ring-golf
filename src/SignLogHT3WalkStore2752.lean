import SignLogHT3WalkHeap2752

/-!
The heap after one insertion into a nonroot frame `j` (a tip or a pair record), in any image
(docs/reduction/HT3FirstPassWalk2752.md).

The insertion is the hash store (`TopHash.Saved`) followed by the twin scan (`TopTwins.Exit`),
from a state with the same memory and frame register as `s`.

* `store_mem` : every doubleword other than frame `j`'s START/END doubleword, outside the ports
  and outside list `j`'s area, is unchanged.
* `Heap.after_store` : the heap invariant holds with the count of frame `j` raised by one.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {r s t u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word}
  {j : Nat} {a : BitVec 256} {l rr : Word} {m : Nat} {base : Word}

/-- The facts of one insertion that the heap update reads. -/
structure Store (s t u v : MachineState) (n : Nat) (base : Word) : Prop where
  mem : t.mem = s.mem
  frame : t.getReg .x4 = s.getReg .x4
  saved : ∃ a l rr m, TopHash.Saved t u a l rr m
  exit : TopTwins.Exit u v n base

theorem slot_nat_of (heap : Heap r s c st cur) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hj : j < 824) :
    (TopHash.slot s).toNat = listStart r j + 32 * c j ∧
      (TopHash.start s).toNat = listStart r j := by
  constructor
  · rw [TopHash.slot, ptr, toNat_zext32, ← heap.finish j lo hj]; rfl
  · rw [TopHash.start, ptr, toNat_zext32, ← heap.start j (by omega) hj]; rfl

/-- Local form for the second pass, when already filtered children
need no longer satisfy the lazy heap invariant. -/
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
  have slotT : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have startT : TopHash.start t = TopHash.start s := by
    rw [TopHash.start, TopHash.start, e.frame, gt]
  have x4p : p.getReg .x4 = t.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans
    (e.frame.trans ptr)
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * n := by
    rw [entry.out, pslot, slotT, slotN]
  have startP : TopHash.start p = TopHash.start t := by
    rw [TopHash.start, TopHash.start, x4p,
      parsed.mem _ (.inr (by rw [e.frame, ptr, frame_nat (by omega)]; omega))]
  have x16u : (u.getReg .x16).toNat = listStart r j := by
    rw [entry.scan, startP, startT, startN]
  unfold listArea at nl
  -- the twin scan changes nothing outside the two flag words in list `j`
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
    rcases np with np|rfl
    · apply parsed.mem
      unfold portArea at np; omega
    · exact parsed.tree
  rw [vw, wu, up, pt, gt]

theorem store_mem_at {n : Nat} (ptr : s.getReg .x4 = frame j)
    (hj : j < 824) (room : n < cap j) (e : Store s t u v n base)
    (slotN : (TopHash.slot s).toNat = listStart r j + 32 * n)
    (startN : (TopHash.start s).toNat = listStart r j)
    (llo : 0x9ee00 ≤ listStart r j)
    (ltop : listStart r j + 32 * cap j ≤ 0xff6000) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q := by
  intro q ne np nl
  exact store_mem_tree ptr hj room e slotN startN llo ltop q ne (.inl np) nl

theorem store_mem (heap : Heap r s c st cur) (shape : Shape r M) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j) (e : Store s t u v (c j) base) :
    ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q := by
  obtain ⟨slotN,startN⟩ := slot_nat_of heap ptr lo hj
  exact store_mem_at ptr hj room e slotN startN (shape.listLo j lo hj) (shape.listTop j lo hj)

theorem Heap.after_store (heap : Heap r s c st cur) (shape : Shape r M)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) :
    Heap r v (Function.update c j (c j + 1)) st cur := by
  have keep := store_mem heap shape ptr lo hj room e
  have llo := shape.listLo j lo hj
  have ltop := shape.listTop j lo hj
  obtain ⟨a, l, rr, m, p, parsed, pslot, entry⟩ := e.saved
  have gt (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, e.mem]
  obtain ⟨slotN, startN⟩ := slot_nat_of heap ptr lo hj
  have x4p : p.getReg .x4 = t.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans
    (e.frame.trans ptr)
  have slotT : TopHash.slot t = TopHash.slot s := by
    rw [TopHash.slot, TopHash.slot, e.frame, gt]
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * c j := by
    rw [entry.out, pslot, slotT, slotN]
  have fj := frame_nat (j := j) (by omega)
  -- the frame doubleword of `j` before the twin scan equals that of `s`
  have uj : u.getMem (frame j) = s.getMem (frame j) := by
    rw [entry.mem _ (.inl (by rw [pslot, slotT, slotN, fj]; omega)),
      parsed.mem _ (.inr (by rw [fj]; omega)), gt]
  -- frames other than `j`, and the STEP/CUR doublewords, are unchanged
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
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self]
      unfold listEnd
      rw [← x4u, e.exit.newEnd, x8u]; ring
    · have h : v.getMem (frame k) = s.getMem (frame k) := by
        simpa using other k (by omega) k2 0 (by decide) (.inl hk)
      rw [Function.update_of_ne hk]
      unfold listEnd; rw [h]; exact heap.finish k k1 k2
  · intro k k1 k2
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact heap.bound k k1 k2
  · intro k k1 k2
    rw [word_lo v _ 24 rfl rfl, lo32, other k k1 (by omega) 24 (by decide) (.inr (by decide)),
      ← lo32, ← word_lo s _ 24 rfl rfl]
    exact heap.step k k1 k2
  · intro k k1 k2
    rw [word_hi v _ 28 24 rfl rfl, hi32, other k k1 (by omega) 24 (by decide) (.inr (by decide)),
      ← hi32, ← word_hi s _ 28 24 rfl rfl]
    exact heap.cursor k k1 k2
  · intro q nw
    have nf : q ≠ frame j := fun eq => nw (.inr (.inl ⟨j, by omega, hj, .inl eq⟩))
    have np : ¬ portArea q := fun h => nw (.inl h)
    have nl : ¬ listArea r j q := fun h => nw (.inr (.inr ⟨j, lo, hj, h⟩))
    rw [keep q nf np nl]
    exact heap.outside q nw

#print axioms store_mem_tree
#print axioms store_mem_at
#print axioms store_mem
#print axioms Heap.after_store

end Alias29.U2752.SignerLog.HT3Walk
