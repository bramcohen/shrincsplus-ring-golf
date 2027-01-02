import SignLogHT3WalkExhaust2752
import SignLogHT3WalkPair2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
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
end
section
open TopSeek (loc Span)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x q : Nat}

structure MatchAt (r u : MachineState) (j x q : Nat) : Prop where
  ptr : u.getReg .x4 = frame j
  side : (u.getReg .x14).toNat = x % 2
  cursor : (u.getReg .x16).toNat = listStart r (otherChild j x) + 32 * q
  drawn : (u.getReg .x20).toNat = listStart r (drawChild j x) + 32 * (x / 2)

theorem loc_pair (b : Word) : TopSeek.loc b 99 = TopSeek.loc b 65 + 136 := by
  simp only [TopSeek.loc]; bv_omega

theorem loc_resume (b : Word) : TopTwins.target (TopSeek.loc b 65 + 308) 0 = TopSeek.loc b 18 := by
  rw [TopTwins.target, if_pos rfl]; simp only [TopSeek.loc]; bv_omega

theorem inList_of (heap : Heap r s c st cur) {k i : Nat} {p : Word} (lo : 2 ≤ k) (hk : k < 824)
    (eq : p.toNat = listStart r k + 32 * i) (room : i < c k) : InList s k p :=
  ⟨i, by rw [heap.start k (by omega) hk]; exact eq,
    by rw [heap.start k (by omega) hk, heap.finish k lo hk]; omega⟩

theorem match_insert (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (shape : Shape r M) (heap : Heap r u c st cur) (rec : Records u)
    (ports : TopHash.Ports u) (x6 : u.getReg .x6 = frame 1) (mode : u.getReg .x7 = 0)
    (pc : u.pc = loc b 43) (at43 : MatchAt r u j x q)
    (lo : 2 ≤ j) (hj : j < 412) (room : c j < cap j)
    (hd : x / 2 < c (drawChild j x)) (hq1 : 1 ≤ q) (hq : q ≤ c (otherChild j x)) (hash : Hash) :
    ∃ v kk, FixedSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c j + 8 ∧
      v.pc = loc b 18 ∧ v.getReg .x4 = frame j ∧
      (∀ i, i ∉ storeScratch → i ∉ TopSeek.scratch → v.getReg i = u.getReg i) ∧
      Heap r v (Function.update c j (c j + 1)) st (Function.update cur j (u.getReg .x16)) ∧
      Records v := by
  have d2 : 2 ≤ drawChild j x := by unfold drawChild; omega
  have d3 : drawChild j x < 824 := by unfold drawChild; omega
  have o2 : 2 ≤ otherChild j x := by unfold otherChild; omega
  have o3 : otherChild j x < 824 := by unfold otherChild; omega
  have dlo := shape.listLo _ d2 d3
  have dal := shape.listAlign _ d2 d3
  have dtop := shape.listTop _ d2 d3
  have dcap := heap.bound _ d2 d3
  have olo := shape.listLo _ o2 o3
  have oal := shape.listAlign _ o2 o3
  have otop := shape.listTop _ o2 o3
  have ocap := heap.bound _ o2 o3
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega

  obtain ⟨t, run, tpc, w, x17, x18⟩ :=
    TopSeek.matched seekCode pc (by rw [at43.ptr]; exact frame_span (by omega))
  have x16small : (u.getReg .x16).toNat < 2^32 := by rw [at43.cursor]; omega
  have ht : Heap r t c st (Function.update cur j (u.getReg .x16)) := by
    have := heap.after_cursor at43.ptr (by omega) hj w
    rwa [ptr_truncate x16small] at this
  have sa := stateAddr_frame (s := u) at43.ptr
  have rt : Records t := by
    apply Records.of_agree rec shape heap
    intro q' hq'
    exact w.keep q' (by rw [sa]; exact agree_write (by omega) hq')
  have tr (i : Reg) (hi : i ∉ TopSeek.scratch) : t.getReg i = u.getReg i := w.regs i hi
  have ptrT : t.getReg .x4 = frame j := by rw [w.frame, at43.ptr]

  have prev : (u.getReg .x16 - 32).toNat = listStart r (otherChild j x) + 32 * (q - 1) := by
    rw [BitVec.toNat_sub, show (32 : Word).toNat = 32 from rfl, at43.cursor]
    omega
  have inDraw : InList t (drawChild j x) (u.getReg .x20) :=
    inList_of ht d2 d3 at43.drawn hd
  have inOther : InList t (otherChild j x) (u.getReg .x16 - 32) :=
    inList_of ht o2 o3 prev (by omega)
  have sides : InList t (2*j) (t.getReg .x17) ∧ InList t (2*j+1) (t.getReg .x18) := by
    rw [x17, x18]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have z : (u.getReg .x14 != 0) = false := by
        have : u.getReg .x14 = 0 := by
          apply BitVec.eq_of_toNat_eq; rw [at43.side, h]; rfl
        rw [this]; rfl
      simp only [z, Bool.false_eq_true, if_false]
      have e1 : drawChild j x = 2*j := by unfold drawChild; omega
      have e2 : otherChild j x = 2*j+1 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inDraw, inOther⟩
    · have z : (u.getReg .x14 != 0) = true := by
        have : u.getReg .x14 ≠ 0 := by
          intro e; have := congrArg BitVec.toNat e; rw [at43.side, h] at this; exact absurd this (by decide)
        simpa using this
      simp only [z, if_true]
      have e1 : drawChild j x = 2*j+1 := by unfold drawChild; omega
      have e2 : otherChild j x = 2*j := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inOther, inDraw⟩
  have span16 {k : Nat} {p : Word} (k2 : 2 ≤ k) (k3 : k < 824) (h : InList t k p) :
      TopHash.Span p 16 := by
    obtain ⟨i, eq, rm⟩ := h
    have := shape.listLo k k2 k3
    have := shape.listAlign k k2 k3
    have := shape.listTop k k2 k3
    have := ht.start k (by omega) k3
    have := ht.finish k k2 k3
    have := ht.bound k k2 k3
    exact ⟨by omega, by omega, by omega⟩

  obtain ⟨space, fit, modEq, aligned, entries, slotRoom, fa, before, nodeSpan⟩ :=
    ht.store_inputs shape ptrT lo (by omega) room
  have portsT : TopHash.Ports t := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := ports
    exact ⟨(tr .x5 (by decide)).trans a1, (tr .x10 (by decide)).trans a2,
      (tr .x11 (by decide)).trans a3, (tr .x12 (by decide)).trans a4,
      (tr .x27 (by decide)).trans a5⟩
  have nonroot : t.getReg .x4 ≠ t.getReg .x6 := by
    rw [ptrT, tr .x6 (by decide), x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  have ready : TopHash.PairReady t :=
    ⟨portsT, nonroot, nodeSpan, span16 (by omega) (by omega) sides.1,
      span16 (by omega) (by omega) sides.2⟩
  obtain ⟨u1, v, kk, path, hkk, exit, vpc, saved⟩ :=
    pair_insert tips twins (by rw [tpc, loc_pair]) ready space fit modEq aligned entries
      slotRoom fa before hash
  have store : Store t t u1 v (c j) (TopSeek.loc b 65 + 308) :=
    ⟨rfl, rfl, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := ht.after_store shape ptrT lo (by omega) room store
  have memKeep := store_mem ht shape ptrT lo (by omega) room store
  obtain ⟨old, new0, new1⟩ := store_ptr ht shape ptrT lo (by omega) room saved exit
  have rv := Records.after_pair rt shape ht hv lo hj memKeep old new0 new1 sides.1 sides.2
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = t.getReg i :=
    Store.regs ⟨RegsPreserved.refl _ _, rfl⟩ saved exit i hi
  refine ⟨v, kk, FixedSegment.steps run path.fixed, hkk, ?_, ?_, ?_, hv, rv⟩
  · rw [vpc, tr .x7 (by decide), mode, loc_resume]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), ptrT]
  · intro i h1 h2; rw [regs i h1, tr i h2]
end
#print axioms match_insert
end Alias29.U2752.SignerLog.HT3Walk
