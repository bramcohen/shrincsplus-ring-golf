import SignLogHT3WalkExhaust2752

/-!
The record pointers after a pair insertion (docs/reduction/HT3FirstPassWalk2752.md, event 6).

* `store_ptr` : the pointer doubleword `+16` of an old record of list `j` is unchanged; that of
  the new record holds the two saved source pointers.
* `Records.after_pair` : if the two sources are records of the children `2j` and `2j+1`, the
  record invariant holds after the insertion.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {r s u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word}
  {j : Nat} {a : BitVec 256} {l rr : Word} {m : Nat} {base : Word}

theorem store_ptr (heap : Heap r s c st cur) (shape : Shape r M) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hj : j < 824) (room : c j < cap j)
    (saved : TopHash.Saved s u a l rr m) (exit : TopTwins.Exit u v (c j) base) :
    (∀ i, i < c j → v.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16)) =
        s.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16))) ∧
      extractWord32 (v.getMem (BitVec.ofNat 64 (listStart r j + 32*c j + 16))) 0 = l.truncate 32 ∧
      extractWord32 (v.getMem (BitVec.ofNat 64 (listStart r j + 32*c j + 16))) 1 = rr.truncate 32 := by
  obtain ⟨p, parsed, pslot, entry⟩ := saved
  obtain ⟨slotN, startN⟩ := slot_nat_of heap ptr lo hj
  have x4p : p.getReg .x4 = s.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans x4p).trans ptr
  have x8u : (u.getReg .x8).toNat = listStart r j + 32 * c j := by
    rw [entry.out, pslot, slotN]
  have startP : TopHash.start p = TopHash.start s := by
    rw [TopHash.start, TopHash.start, x4p,
      parsed.mem _ (.inr (by rw [ptr, frame_nat (by omega)]; omega))]
  have x16u : (u.getReg .x16).toNat = listStart r j := by
    rw [entry.scan, startP, startN]
  have llo := shape.listLo j lo hj
  have ltop := shape.listTop j lo hj
  have fj := frame_nat (j := j) (by omega)
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have qN (i : Nat) (hi : i ≤ c j) :
      (BitVec.ofNat 64 (listStart r j + 32*i + 16)).toNat = listStart r j + 32*i + 16 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the twin scan leaves every `+16` doubleword of list `j` alone
  have twin (i : Nat) (hi : i ≤ c j) :
      v.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16)) =
        u.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16)) := by
    obtain ⟨w, out, _, rest⟩ := exit.scan
    have nf : BitVec.ofNat 64 (listStart r j + 32*i + 16) ≠ u.getReg .x4 := by
      rw [x4u]; intro e; have := congrArg BitVec.toNat e; rw [qN i hi, fj] at this; omega
    rw [rest _ nf]
    rcases out with ⟨_, _, same⟩ | ⟨i', hi', _, _, _, mark⟩
    · exact same _
    · rw [mark]
      have n1 : BitVec.ofNat 64 (listStart r j + 32*i + 16) ≠ u.getReg .x8 + 24 := by
        intro e; have := congrArg BitVec.toNat e
        rw [qN i hi, BitVec.toNat_add, x8u, show (24 : Word).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)] at this
        omega
      have n2 : BitVec.ofNat 64 (listStart r j + 32*i + 16) ≠ TopTwins.slot u i' + 24 := by
        intro e; have := congrArg BitVec.toNat e
        rw [qN i hi, TopTwins.slot, BitVec.toNat_add, BitVec.toNat_add, x16u, BitVec.toNat_ofNat,
          show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (a := 32*i') (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [if_neg n1, if_neg n2]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [twin i (by omega), entry.mem _ (by rw [pslot, slotN, qN i (by omega)]; omega),
      parsed.mem _ (.inr (by rw [qN i (by omega)]; omega))]
  · have e : BitVec.ofNat 64 (listStart r j + 32*c j + 16) = TopHash.slot p + 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [qN _ le_rfl, BitVec.toNat_add, pslot, slotN, show (16 : Word).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [twin _ le_rfl, e]; exact entry.left
  · have e : BitVec.ofNat 64 (listStart r j + 32*c j + 16) = TopHash.slot p + 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [qN _ le_rfl, BitVec.toNat_add, pslot, slotN, show (16 : Word).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [twin _ le_rfl, e]; exact entry.right

theorem ptr_truncate {q : Word} (h : q.toNat < 2^32) :
    ((q.truncate 32).zeroExtend 64 : Word) = q := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zext32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem Records.after_pair (rec : Records s) (shape : Shape r M) (hs : Heap r s c st cur)
    (hv : Heap r v (Function.update c j (c j + 1)) st cur) (lo : 2 ≤ j) (hj : j < 412)
    (keep : ∀ q, q ≠ frame j → ¬ portArea q → ¬ listArea r j q → v.getMem q = s.getMem q)
    (old : ∀ i, i < c j → v.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16)) =
        s.getMem (BitVec.ofNat 64 (listStart r j + 32*i + 16)))
    (new0 : extractWord32 (v.getMem (BitVec.ofNat 64 (listStart r j + 32*c j + 16))) 0 =
      l.truncate 32)
    (new1 : extractWord32 (v.getMem (BitVec.ofNat 64 (listStart r j + 32*c j + 16))) 1 =
      rr.truncate 32)
    (hl : InList s (2*j) l) (hr : InList s (2*j+1) rr) : Records v := by
  have le : ∀ k, 2 ≤ k → k < 824 → c k ≤ Function.update c j (c j + 1) k := by
    intro k _ _
    by_cases h : k = j
    · subst h; simp
    · rw [Function.update_of_ne h]
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have grow (k : Nat) (k1 : 2 ≤ k) (k2 : k < 824) (q : Word) (h : InList s k q) : InList v k q :=
    InList.grow hs hv le k1 k2 h
  have small (k : Nat) (k1 : 2 ≤ k) (k2 : k < 824) (q : Word) (h : InList s k q) :
      q.toNat < 2^32 := by
    obtain ⟨i, eq, room⟩ := h
    have := shape.listTop k k1 k2
    have := hs.start k (by omega) k2
    have := hs.finish k k1 k2
    have := hs.bound k k1 k2
    omega
  intro j' j1 j2 p hp bb hb
  obtain ⟨i, eq, room⟩ := hp
  have st0 := hv.start j' (by omega) (by omega)
  have fin := hv.finish j' j1 (by omega)
  have llo := shape.listLo j' j1 (by omega)
  have ltop := shape.listTop j' j1 (by omega)
  have bnd := hv.bound j' j1 (by omega)
  have pq : p + 16 = BitVec.ofNat 64 (listStart r j' + 32*i + 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl, BitVec.toNat_ofNat, eq, st0,
      Nat.mod_eq_of_lt (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
  by_cases e : j' = j
  · subst e
    rw [Function.update_self] at fin bnd
    rw [st0, fin] at room
    by_cases hi : i < c j'
    · rw [pq, old i hi]
      have inS : InList s j' (BitVec.ofNat 64 (listStart r j' + 32*i + 16) - 16) := by
        refine ⟨i, ?_, ?_⟩
        · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (16 : Word).toNat = 16 from rfl,
            hs.start j' (by omega) (by omega)]
          rw [Nat.mod_eq_of_lt (a := listStart r j' + 32*i + 16) (by omega)]
          omega
        · rw [hs.start j' (by omega) (by omega), hs.finish j' j1 (by omega)]; omega
      have := rec j' j1 j2 _ inS bb hb
      rw [show BitVec.ofNat 64 (listStart r j' + 32*i + 16) - 16 + 16 =
        BitVec.ofNat 64 (listStart r j' + 32*i + 16) by bv_omega] at this
      exact grow _ (by omega) (by omega) _ this
    · have ic : i = c j' := by omega
      subst ic
      rw [pq]
      have h2 := hs.start (2*j') (by omega) (by omega)
      unfold Signer.SaveTop.ptr
      rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl
      · rw [new0, ptr_truncate (small _ (by omega) (by omega) _ hl)]
        exact grow _ (by omega) (by omega) _ hl
      · rw [new1, ptr_truncate (small _ (by omega) (by omega) _ hr)]
        exact grow _ (by omega) (by omega) _ hr
  · rw [Function.update_of_ne e] at fin bnd
    have same : v.getMem (p+16) = s.getMem (p+16) := by
      have pN : (p+16).toNat = listStart r j' + 32*i + 16 := by
        rw [pq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply keep
      · intro e2; have := congrArg BitVec.toNat e2
        rw [pN, frame_nat (by omega)] at this; omega
      · unfold portArea; omega
      · unfold listArea
        rcases Nat.lt_or_gt_of_ne e with h | h
        · have := shape.apart j' j j1 h (by omega); omega
        · have := shape.apart j j' lo h (by omega); have := shape.listTop j lo (by omega); omega
    rw [same]
    have inS : InList s j' p := by
      refine ⟨i, ?_, ?_⟩
      · rw [eq, st0, hs.start j' (by omega) (by omega)]
      · rw [hs.start j' (by omega) (by omega), hs.finish j' j1 (by omega)]; rw [st0, fin] at room; omega
    exact grow _ (by omega) (by omega) _ (rec j' j1 j2 p inS bb hb)

#print axioms store_ptr
#print axioms Records.after_pair

end Alias29.U2752.SignerLog.HT3Walk
