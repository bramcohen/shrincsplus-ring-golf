import SignLogBootSeek2752

/-! Pair appends, resumed matching and the first-pass continuation.
See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x q : Nat}

theorem AgreeAt.after {t : MachineState} {w : Word} (tags : AgreeAt u)
    (ptr : u.getReg .x4 = frame j) (hj : j < 824) (write : TopSeek.Write u t w)
    (x17 : t.getReg .x17 = (if u.getReg .x14 != 0 then u.getReg .x16 - 32 else u.getReg .x20))
    (x18 : t.getReg .x18 = (if u.getReg .x14 != 0 then u.getReg .x20 else u.getReg .x16 - 32))
    (left : 0x9ee00 ≤ (u.getReg .x16 - 32).toNat)
    (right : 0x9ee00 ≤ (u.getReg .x20).toNat) : Paired t := by
  have lab (p : Word) (hp : 0x9ee00 ≤ p.toNat) : label t p = label u p := by
    have ne : p + 24 ≠ TopSeek.stateAddr u := by
      rw [TopSeek.stateAddr,ptr]
      intro eq
      have e := congrArg (fun z : Word => z - 24) eq
      have same : p = frame j := by simpa only [BitVec.add_sub_cancel] using e
      rw [same] at hp
      exact (Nat.not_le_of_gt (frame_lt hj)) hp
    change (extractWord32 (t.getMem (p+24)) 0).zeroExtend 64 =
      (extractWord32 (u.getMem (p+24)) 0).zeroExtend 64
    rw [write.keep _ ne]
  rw [Paired,x17,x18]
  unfold AgreeAt at tags
  split <;> rw [lab _ left,lab _ right]
  · exact tags
  · exact tags.symm

#print axioms AgreeAt.after

theorem match_insert_writes (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (shape : Shape r M) (heap : Heap r u c st cur) (rec : Records u)
    (ports : TopHash.Ports u) (x6 : u.getReg .x6 = frame 1) (mode : u.getReg .x7 = 0)
    (pc : u.pc = loc b 43) (matched : AgreeAt u) (at43 : MatchAt r u j x q)
    (lo : 2 ≤ j) (hj : j < 412) (room : c j < cap j)
    (hd : x / 2 < c (drawChild j x)) (hq1 : 1 ≤ q) (hq : q ≤ c (otherChild j x)) (hash : Hash) :
    ∃ v kk, ExtendsWrites hash u v ∧ LiveSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c j + 8 ∧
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
  -- matched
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
  -- the two sources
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
  -- the pair insertion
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
  have ext : ExtendsWrites hash u v := by
    intro a path
    have pw := path.write at43.ptr (by omega) w
    have tags := matched.after at43.ptr (by omega) w x17 x18
      (by rw [prev]; omega) (by rw [at43.drawn]; have := shape.listLo _ (by omega) d3; omega)
    have inp := (ready.call tips (by rw [tpc, loc_pair])).input
    refine pw.put ptrT lo (by omega) room ?_ store (.pair hj sides.1 sides.2 saved)
      (.pair hj fit modEq sides.1 sides.2 tags (by rw [inp] at saved; exact saved))
    rw [ht.finish j lo (by omega), ht.start j (by omega) (by omega)]
  refine ⟨v, kk, ext, LiveSegment.steps run path, hkk, ?_, ?_, ?_, hv, rv⟩
  · rw [vpc, tr .x7 (by decide), mode, loc_resume]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), ptrT]
  · intro i h1 h2; rw [regs i h1, tr i h2]

#print axioms match_insert_writes
end

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {q u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {f x p : Nat}

theorem match_one_writes (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (shape : Shape q M) (heap : HeapUpTo f q u c st cur) (mem : JMem q u f c)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24)
    (ports : TopHash.Ports u) (x6 : u.getReg .x6 = frame 1) (mode : u.getReg .x7 = 1)
    (pc : u.pc = loc b 43) (matched : AgreeAt u) (at43 : MatchAt q u f x p)
    (lo : 2 ≤ f) (hf : f < 412) (room : c f < cap f)
    (hd : x / 2 < c (drawChild f x)) (hq1 : 1 ≤ p) (hq : p ≤ c (otherChild f x)) (hash : Hash) :
    ∃ v kk, ExtendsWrites hash u v ∧ LiveSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c f + 8 ∧
      v.pc = b ∧ v.getReg .x4 = frame f ∧
      (∀ i, i ∉ storeScratch → i ∉ TopSeek.scratch → v.getReg i = u.getReg i) ∧
      HeapUpTo f q v (Function.update c f (c f + 1)) st (Function.update cur f (u.getReg .x16)) ∧
      LazyKeep q u v f := by
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have dcap := mem.bound _ d2 d3
  have ocap := mem.bound _ o2 o3
  have olo := shape.listLo _ (by omega) o3
  have otop := shape.listTop _ (by omega) o3
  -- matched
  obtain ⟨t, run, tpc, w, x17, x18⟩ :=
    TopSeek.matched seekCode pc (by rw [at43.ptr]; exact frame_span (by omega))
  have x16small : (u.getReg .x16).toNat < 2^32 := by rw [at43.cursor]; omega
  have ht : HeapUpTo f q t c st (Function.update cur f (u.getReg .x16)) := by
    have := heap.after_cursor at43.ptr (by omega) hf w
    rwa [ptr_truncate x16small] at this
  have sa := stateAddr_frame (s := u) at43.ptr
  have keepT : LazyKeep q u t f := fun a _ h24 _ _ => w.keep a (by rw [sa]; exact h24)
  have tr (i : Reg) (hi : i ∉ TopSeek.scratch) : t.getReg i = u.getReg i := w.regs i hi
  have ptrT : t.getReg .x4 = frame f := by rw [w.frame, at43.ptr]
  -- the children's lists are unchanged by the cursor write
  have inT {k : Nat} {y : Word} (fk : f < k) (hk : k < 824) (h : InList u k y) : InList t k y := by
    have e : t.getMem (frame k) = u.getMem (frame k) := w.keep _ (by
      rw [sa]; exact agree_write (by omega) (.inr ⟨k, hk, rfl⟩))
    obtain ⟨i, a1, a2⟩ := h
    exact ⟨i, by unfold listStart at a1 ⊢; rw [e]; exact a1,
      by unfold listStart listEnd at a2 ⊢; rw [e]; exact a2⟩
  have prev : (u.getReg .x16 - 32).toNat = listStart q (otherChild f x) + 32 * (p - 1) := by
    rw [BitVec.toNat_sub, show (32 : Word).toNat = 32 from rfl, at43.cursor]
    omega
  have inDraw : InList t (drawChild f x) (u.getReg .x20) :=
    inT d2 d3 (inList_done heap mem d2 d3 at43.drawn hd)
  have inOther : InList t (otherChild f x) (u.getReg .x16 - 32) :=
    inT o2 o3 (inList_done heap mem o2 o3 prev (by omega))
  have sides : InList t (2*f) (t.getReg .x17) ∧ InList t (2*f+1) (t.getReg .x18) := by
    rw [x17, x18]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have z : (u.getReg .x14 != 0) = false := by
        have : u.getReg .x14 = 0 := by
          apply BitVec.eq_of_toNat_eq; rw [at43.side, h]; rfl
        rw [this]; rfl
      simp only [z, Bool.false_eq_true, if_false]
      have e1 : drawChild f x = 2*f := by unfold drawChild; omega
      have e2 : otherChild f x = 2*f+1 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inDraw, inOther⟩
    · have z : (u.getReg .x14 != 0) = true := by
        have : u.getReg .x14 ≠ 0 := by
          intro e; have := congrArg BitVec.toNat e; rw [at43.side, h] at this; exact absurd this (by decide)
        simpa using this
      simp only [z, if_true]
      have e1 : drawChild f x = 2*f+1 := by unfold drawChild; omega
      have e2 : otherChild f x = 2*f := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inOther, inDraw⟩
  have span16 {k : Nat} {y : Word} (fk : f < k) (k3 : k < 824) (h : InList t k y) :
      TopHash.Span y 16 := by
    obtain ⟨i, eq, rm⟩ := h
    have := shape.listLo k (by omega) k3
    have := shape.listAlign k (by omega) k3
    have := shape.listTop k (by omega) k3
    have := ht.start k (by omega) k3
    have e : t.getMem (frame k) = u.getMem (frame k) := w.keep _ (by
      rw [sa]; exact agree_write (by omega) (.inr ⟨k, k3, rfl⟩))
    have le : listEnd t k ≤ listStart q k + 64 * cap k := by
      unfold listEnd; rw [e]; exact (mem.ends k fk k3).2
    have := top k (by omega) k3
    exact ⟨by omega, by unfold MEMORY_BYTES; omega, by omega⟩
  -- the pair insertion
  obtain ⟨space, fit, modEq, aligned, entries, slotRoom, fa, before, nodeSpan⟩ :=
    ht.store_inputs shape ptrT lo le_rfl (by omega) room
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
  have store : Store t t u1 v (c f) (TopSeek.loc b 65 + 308) :=
    ⟨rfl, rfl, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := ht.after_store shape ptrT lo le_rfl (by omega) room store
  have memKeep := store_mem' ht shape ptrT lo le_rfl (by omega) room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = t.getReg i :=
    Store.regs ⟨RegsPreserved.refl _ _, rfl⟩ saved exit i hi
  have ext : ExtendsWrites hash u v := by
    intro a path
    have pw := path.write at43.ptr (by omega) w
    have tags := matched.after at43.ptr (by omega) w x17 x18
      (by rw [prev]; omega) (by rw [at43.drawn]; have := shape.listLo _ (by omega) d3; omega)
    have inp := (ready.call tips (by rw [tpc, loc_pair])).input
    refine pw.put ptrT lo (by omega) room ?_ store (.pair hf sides.1 sides.2 saved)
      (.pair hf fit modEq sides.1 sides.2 tags (by rw [inp] at saved; exact saved))
    rw [ht.finish f lo le_rfl (by omega), ht.start f (by omega) (by omega)]
  refine ⟨v, kk, ext, LiveSegment.steps run path, hkk, ?_, ?_, ?_, hv,
    keepT.trans fun a h1 _ h3 h4 => memKeep a h1 h3 h4⟩
  · rw [vpc, tr .x7 (by decide), mode, target_one]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), ptrT]
  · intro i h1 h2; rw [regs i h1, tr i h2]

#print axioms match_one_writes
end

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x q : Nat}

theorem Inv.resume_match_writes (inv : Inv b r M (.resume k) s c st cur)
    (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash)
    (nonroot : 2 ≤ k/2)
    {t0 : MachineState} (run0 : Steps im s 6 6 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 (k/2) (st (k/2)) 0)
    {n i : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 43)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x14 : u.getReg .x14 = t0.getReg .x14)
    (x20 : u.getReg .x20 = TopSeek.current t0)
    (cur20 : (TopSeek.current t0).toNat = listStart r (drawChild (k/2) (st (k/2))) + 32 * (st (k/2) / 2))
    (hi : i < owed (st (k/2))) (hn : n = 10 + 4 * (i + 1))
    (matched : AgreeAt u) (x16 : (u.getReg .x16).toNat = listStart r (otherChild (k/2) (st (k/2))) + 32 * (0 + i + 1)) :
    ∃ v o, ExtendsWrites hash s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 89 + 7 * c (k/2) + 4 * (i + 1) ∧
      Inv b r M (.resume (k/2)) v (Function.update c (k/2) (c (k/2) + 1)) st
        (Function.update cur (k/2) (u.getReg .x16)) ∧
      o + mu r (.resume (k/2)) (Function.update c (k/2) (c (k/2) + 1)) st
        (Function.update cur (k/2) (u.getReg .x16)) < mu r (.resume k) c st cur ∧
      1 + beta (Function.update c (k/2) (c (k/2) + 1)) = beta c := by
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have hk : k < 824 := inv.range.2.1
  have rcv := inv.received k rfl
  have kp : Kept s u := keep0.trans keep
  have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
    rw [← rcv.child]; exact rcv.count
  have kAnc : Anc (k/2) k := ⟨1, le_rfl, by simp, by omega⟩
  obtain ⟨_, room⟩ := inv.above (k/2) kAnc
  have room := room nonroot
  have hu := inv.heap.congr kp.mem
  have ur (i : Reg) (h : i ∈ kept) : u.getReg i = r.getReg i := by
    rw [kp.regs i (kept_safe h)]; exact inv.regs i h
  have ports : TopHash.Ports u := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.ports
    exact ⟨(ur .x5 (by decide)).trans a1, (ur .x10 (by decide)).trans a2,
      (ur .x11 (by decide)).trans a3, (ur .x12 (by decide)).trans a4,
      (ur .x27 (by decide)).trans a5⟩
  have at43 : MatchAt r u (k/2) (st (k/2)) (i+1) :=
    ⟨by rw [x4, at24.ptr], by rw [x14, at24.side], by rw [x16]; ring_nf, by rw [x20, cur20]⟩
  obtain ⟨v, kk, ext, path, hkk, vpc, x4v, regs, hv, rv⟩ :=
    match_insert_writes seekCode tips twins inv.shape hu (inv.records.of_mem kp.mem) ports
      ((ur .x6 (by decide)).trans inv.rootReg)
      (by rw [kp.regs .x7 (by decide)]; exact inv.mode) pc matched at43 nonroot (by omega) room
      (by rw [rc]; omega) (by omega) (by rw [rcv.other]; omega) hash
  have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
  have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
  have xlt : st (k/2) < stepCap (k/2) :=
    step_lt_cap (by omega) (by rw [← rcv.other]; exact inv.heap.bound _ o2 o3)
  have wN : (u.getReg .x16).toNat = listStart r (otherChild (k/2) (st (k/2))) + 32 * (i + 1) := by
    rw [x16]; ring_nf
  have inv' := inv.of_match (j := k/2) (v := v) nonroot (by omega) inv.path.parent
    (fun a ha => inv.above a ha.parent)
    (fun j' j1 j2 e => inv.joinOk j' j1 j2 (fun _ h => by cases h; exact e))
    rcv.other rc vpc x4v
    (fun i h1 h2 => by rw [regs i h1 h2, kp.regs i h2]) hv rv (by omega) (by omega) wN
  have wne : u.getReg .x16 ≠ 0 := by
    intro e; rw [e] at wN
    have := inv.shape.listLo _ o2 o3
    simp at wN <;> omega
  refine ⟨v, 6 + (n + (5 + (60 + kk))),
    fun a p => ext a (p.read kp.mem), .steps run0 (.steps run path), by omega, inv', ?_, ?_⟩
  · have e1 := recLeft_update c nonroot (by omega) room
    have jm : k/2 ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e2 := sum_update' joins (fun i y => joinCost r i (st i) y) cur jm (u.getReg .x16)
    have js := joinCost_suspend (r := r) xlt wne (pos_of wN)
    have c0 : cur (k/2) = 0 := rcv.fresh
    rw [c0] at e2
    simp only [mu, credit, recCost] at e1 e2 ⊢
    have ow : owed (st (k/2)) ≤ st (k/2) / 2 + 1 := by unfold owed; omega
    unfold stepCost at js
    rw [hn]
    omega
  · have := beta_update c nonroot (by omega) room; omega

#print axioms Inv.resume_match_writes
end

section
open TopSeek (loc label Span Kept word)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x : Nat}

theorem Inv.live_match_writes (inv : Inv b r M (.seek j) s c st cur)
    (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash)
    (lo : 2 ≤ j) (hj : j < 412) (live : cur j ≠ 0) (room : c j < cap j)
    {t0 : MachineState} (run0 : Steps im s 15 15 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 j (st j) (pos r j (st j) (cur j)))
    {n i : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 43)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x14 : u.getReg .x14 = t0.getReg .x14)
    (x20 : u.getReg .x20 = TopSeek.current t0)
    (cur20 : (TopSeek.current t0).toNat = listStart r (drawChild j (st j)) + 32 * (st j / 2))
    (hi : pos r j (st j) (cur j) + i < owed (st j)) (hn : n = 10 + 4 * (i + 1))
    (matched : AgreeAt u) (x16 : (u.getReg .x16).toNat =
      listStart r (otherChild j (st j)) + 32 * (pos r j (st j) (cur j) + i + 1)) :
    ∃ v o, ExtendsWrites hash s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 98 + 7 * c j + 4 * (i + 1) ∧
      Inv b r M (.resume j) v (Function.update c j (c j + 1)) st
        (Function.update cur j (u.getReg .x16)) ∧
      o + mu r (.resume j) (Function.update c j (c j + 1)) st
        (Function.update cur j (u.getReg .x16)) < mu r (.seek j) c st cur ∧
      1 + beta (Function.update c j (c j + 1)) = beta c := by
  have ok := inv.joinOk j (by omega) hj (fun _ h => by cases h)
  obtain ⟨rc, _⟩ := ok.suspended live
  have kp : Kept s u := keep0.trans keep
  have hu := inv.heap.congr kp.mem
  have ur (i : Reg) (h : i ∈ kept) : u.getReg i = r.getReg i := by
    rw [kp.regs i (kept_safe h)]; exact inv.regs i h
  have ports : TopHash.Ports u := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.ports
    exact ⟨(ur .x5 (by decide)).trans a1, (ur .x10 (by decide)).trans a2,
      (ur .x11 (by decide)).trans a3, (ur .x12 (by decide)).trans a4,
      (ur .x27 (by decide)).trans a5⟩
  set q0 := pos r j (st j) (cur j) with hq0
  have at43 : MatchAt r u j (st j) (q0 + i + 1) :=
    ⟨by rw [x4, at24.ptr], by rw [x14, at24.side], x16, by rw [x20, cur20]⟩
  obtain ⟨v, kk, ext, path, hkk, vpc, x4v, regs, hv, rv⟩ :=
    match_insert_writes seekCode tips twins inv.shape hu (inv.records.of_mem kp.mem) ports
      ((ur .x6 (by decide)).trans inv.rootReg)
      (by rw [kp.regs .x7 (by decide)]; exact inv.mode) pc matched at43 lo hj room
      (by rw [rc]; omega) (by omega) (by rw [ok.other]; omega) hash
  have inv' := inv.of_match (j := j) (v := v) lo hj inv.path (fun a ha => inv.above a ha)
    (fun j' j1 j2 _ => inv.joinOk j' j1 j2 (fun _ h => by cases h))
    ok.other rc vpc x4v
    (fun i h1 h2 => by rw [regs i h1 h2, kp.regs i h2]) hv rv (by omega) (by omega) x16
  have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  have wne : u.getReg .x16 ≠ 0 := by
    intro e; rw [e] at x16
    have := inv.shape.listLo _ o2 o3
    simp at x16
  refine ⟨v, 15 + (n + (5 + (60 + kk))),
    fun a p => ext a (p.read kp.mem), .steps run0 (.steps run path), by omega, inv', ?_, ?_⟩
  · have e1 := recLeft_update c lo (by omega) room
    have jm : j ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e2 := sum_update' joins (fun i y => joinCost r i (st i) y) cur jm (u.getReg .x16)
    have jmv := joinCost_move (r := r) (j := j) (x := st j) live wne rfl (pos_of x16)
      (by omega) (by omega)
    have cr : 50 ≤ seekCredit j := by unfold seekCredit; omega
    simp only [mu, credit, recCost] at e1 e2 ⊢
    rw [hn]
    omega
  · have := beta_update c lo (by omega) room; omega

#print axioms Inv.live_match_writes
end

section
open TopSeek (loc label Span Kept word)
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem Inv.run_cont_writes (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash)
    (post : MachineState → Prop) (K B : Nat)
    {a : MachineState} (cont : ∀ t e bb, ExitR b r M t e bb → (t.pc = loc b 43 → AgreeAt t) → BootEvents hash a t → LiveSegment im hash post t (B + bb) (K + e)) :
    ∀ n (p : Point) (s : MachineState) (c st : Nat → Nat) (cur : Nat → Word),
      mu r p c st cur ≤ n → Inv b r M p s c st cur → BootEvents hash a s →
      LiveSegment im hash post s (beta c + B) (K + mu r p c st cur) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p s c st cur hmu inv path
  have next : ∀ (p' : Point) (s' : MachineState) (c' st' : Nat → Nat) (cur' : Nat → Word),
      mu r p' c' st' cur' < mu r p c st cur → Inv b r M p' s' c' st' cur' → BootEvents hash a s' →
      LiveSegment im hash post s' (beta c' + B) (K + mu r p' c' st' cur') :=
    fun p' s' c' st' cur' h inv' => ih _ (lt_of_lt_of_le h hmu) p' s' c' st' cur' le_rfl inv'
  cases p with
  | seek k =>
    have hk : k < 824 := inv.range.2.1
    have k1 : 1 ≤ k := inv.range.1
    have cr : 50 ≤ mu r (.seek k) c st cur := by
      have : 50 ≤ seekCredit k := by unfold seekCredit; omega
      simp only [mu, credit]; omega
    by_cases root : k = 1
    · subst root
      obtain ⟨t, n', ext, run, hn', inv', hmu'⟩ :=
        inv.descend_writes (hash := hash) seekCode le_rfl (by decide) inv.fresh (fun h => absurd h (by decide))
      exact (LiveSegment.steps run (next _ t c st cur (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
    have k2 : 2 ≤ k := by omega
    have bnd := inv.heap.bound k k2 hk
    by_cases full : c k = cap k
    · obtain ⟨t, run, keep, tpc, x4⟩ := inv.seek_full_data seekCode k2 full
      have ex : ExitR b r M t (mu r (.seek k) c st cur - 4) (beta c) :=
        ⟨.seek k, s, c, st, cur, 4, inv, rfl, by omega, .inl ⟨k, rfl, k2, full, keep, tpc, x4, rfl⟩⟩
      have no : t.pc = loc b 43 → AgreeAt t := by
        intro eq
        have e := congrArg (fun z : Word => z - b) (tpc.symm.trans eq)
        unfold loc at e
        rw [BitVec.add_comm b,BitVec.add_comm b,BitVec.add_sub_cancel,BitVec.add_sub_cancel] at e
        exact absurd e (by decide)
      exact (LiveSegment.steps run (cont t _ _ ex no (path.read keep.mem))).weaken (by omega) (by omega)
    have room : c k < cap k := by omega
    by_cases tip : 412 ≤ k
    · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ := inv.tip_writes seekCode tips twins tip hk room hash
      have tail := next _ v _ st cur (by omega) inv' (ext _ path)
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
    have hj : k < 412 := by omega
    by_cases dem : cur k = 0
    · obtain ⟨t, n', ext, run, hn', inv', hmu'⟩ :=
        inv.descend_writes (hash := hash) seekCode k1 hj dem (fun _ => room)
      exact (LiveSegment.steps run (next _ t c st cur (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
    · obtain ⟨t0, run0, pc0, keep0, at24, p1, p2⟩ := inv.live_range seekCode k2 hj dem room
      have ok := inv.joinOk k k1 hj (fun _ h => by cases h)
      obtain ⟨rc, _⟩ := ok.suspended dem
      have o2 : 2 ≤ otherChild k (st k) := by unfold otherChild; omega
      have o3 : otherChild k (st k) < 824 := by unfold otherChild; omega
      obtain ⟨_, small⟩ := step_small hj (by rw [← ok.other]; exact inv.heap.bound _ o2 o3)
      obtain ⟨u, n', run, keep, x4, x13, x14, x20, cur20, out⟩ :=
        draw_at seekCode (inv.heap.congr keep0.mem) inv.shape pc0
          (by rw [keep0.regs .x7 (by decide)]; exact inv.mode) at24 k1 hj (by omega)
          (Nat.le_of_eq ok.other.symm) p2 (by omega)
      rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, matched, _, _⟩
      · obtain ⟨v, o, ext, runv, inv', hmu'⟩ :=
          inv.live_exhaust_writes (hash := hash) seekCode k2 hj dem run0 keep0 at24 run keep upc x4 x13 hn
        exact (LiveSegment.steps runv (next _ v c _ _ (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
      · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ :=
          inv.live_match_writes seekCode tips twins hash k2 hj dem room run0 keep0 at24 run keep upc x4
            x14 x20 cur20 hi hn matched x16
        have tail := next _ v _ st _ (by omega) inv' (ext _ path)
        exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
  | resume k =>
    have k2 : 2 ≤ k := inv.range.2.2 k rfl
    have hk : k < 824 := inv.range.2.1
    have rcv := inv.received k rfl
    obtain ⟨t0, run0, pc0, keep0, at24⟩ := inv.resume_range seekCode
    have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
    have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
    obtain ⟨xlt, small⟩ :=
      step_small (j := k/2) (x := st (k/2)) (by omega) (by rw [← rcv.other]; exact inv.heap.bound _ o2 o3)
    have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
      rw [← rcv.child]; exact rcv.count
    obtain ⟨u, n', run, keep, x4, x13, x14, x20, cur20, out⟩ :=
      draw_at (j := k/2) seekCode (inv.heap.congr keep0.mem) inv.shape pc0
        (by rw [keep0.regs .x7 (by decide)]; exact inv.mode) at24 (by omega) (by omega)
        (by rw [rc]; omega) (Nat.le_of_eq rcv.other.symm) (Nat.zero_le _) (by omega)
    rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, matched, _, _⟩
    · obtain ⟨v, o, ext, runv, inv', hmu'⟩ :=
        inv.resume_exhaust_writes (hash := hash) seekCode t0 run0 keep0 run keep upc x4 x13 at24 (by rw [hn]; simp)
      exact (LiveSegment.steps runv (next _ v c _ _ (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
    · by_cases root : k/2 = 1
      · have j1 : joinCost r 1 (st 1) (cur 1) ≤ mu r (.resume k) c st cur :=
          joinCost_le_mu le_rfl (by decide)
        have jc := joinCost_ge (r := r) (j := 1) (x := st 1) (by rw [← root]; exact xlt) (cur 1)
        rw [inv.fresh] at jc j1
        simp only [if_true, Nat.add_zero] at jc
        have ow : owed (st 1) ≤ st 1 / 2 + 1 := by unfold owed; omega
        have hi1 : i < owed (st 1) := by rw [← root]; omega
        have cost : 6 + n' ≤ mu r (.resume k) c st cur := by unfold stepCost at jc; omega
        have ex : ExitR b r M u (mu r (.resume k) c st cur - (6 + n')) (beta c) :=
          ⟨.resume k, s, c, st, cur, 6 + n', inv, rfl, by omega, .inr ⟨k, i, rfl, root,
            keep0.trans keep, upc,
            ⟨by rw [x4, at24.ptr, root], by rw [x14, at24.side, root],
              by rw [x16, root, Nat.zero_add], by rw [x20, cur20, root]⟩, hi1,
            by rw [x13, at24.step, root], by omega⟩⟩
        refine (LiveSegment.steps run0 (LiveSegment.steps run (cont u _ _ ex (fun _ => matched) (path.read (keep0.trans keep).mem)))).weaken
          (by omega) ?_
        omega
      · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ :=
          inv.resume_match_writes seekCode tips twins hash (by omega) run0 keep0 at24 run keep upc x4
            x14 x20 cur20 (by omega) (by omega) matched x16
        have tail := next _ v _ st _ (by omega) inv' (ext _ path)
        exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)

#print axioms Inv.run_cont_writes
end

end Alias29.U2752.SignerLog.HT3Walk
