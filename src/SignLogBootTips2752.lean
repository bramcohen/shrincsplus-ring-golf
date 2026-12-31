import SignLogBootPair2752

/-! The direct offer, restart and descending tip pass.
See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

section
open TopSeek (loc Span Kept)
variable {im : Image} {b rb ra : Word} {r s u : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Exit.root_offer_writes {hash : Hash} (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (loc b 65) TopHash.code) (hb : loc b 65 + 648 = rb + 0x5c0)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    {k : Nat} {i : Nat}
    (inv : Inv b r M (.resume k) s c st cur) (root : k / 2 = 1) (keep : Kept s u)
    (pc : u.pc = loc b 43) (matched : AgreeAt u) (at43 : MatchAt r u 1 (st 1) (i+1)) (hi : i < owed (st 1)) :
    ∃ v, ExtendsWrites hash u v ∧ Steps im u 6 6 v ∧ Paired v ∧ RootOffer b rb ra r M c st cur u v := by
  have rcv := inv.received k rfl
  have child : k = drawChild 1 (st 1) := by have e := rcv.child; rw [root] at e; exact e
  have count : c k = st 1 / 2 + 1 := by have e := rcv.count; rw [root] at e; exact e
  have ro : c (otherChild 1 (st 1)) = owed (st 1) := by have e := rcv.other; rw [root] at e; exact e
  have heap := inv.heap.congr keep.mem
  have shape := inv.shape
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have d2 : 2 ≤ drawChild 1 (st 1) := by unfold drawChild; omega
  have d3 : drawChild 1 (st 1) < 824 := by unfold drawChild; omega
  have o2 : 2 ≤ otherChild 1 (st 1) := by unfold otherChild; omega
  have o3 : otherChild 1 (st 1) < 824 := by unfold otherChild; omega
  have dcap := heap.bound _ d2 d3
  have ocap := heap.bound _ o2 o3
  have olo := shape.listLo _ o2 o3
  have otop := shape.listTop _ o2 o3
  have rc : c (drawChild 1 (st 1)) = st 1 / 2 + 1 := by rw [← child]; exact count
  -- matched
  obtain ⟨t, run, tpc, w, x17, x18⟩ :=
    TopSeek.matched seekCode pc (by rw [at43.ptr]; exact frame_span (by omega))
  have ht := heap.after_cursor at43.ptr (by omega) (by omega) w
  have sa := stateAddr_frame (s := u) at43.ptr
  have rt : Records t := by
    apply Records.of_agree (inv.records.congr keep.mem) shape heap
    intro q' hq'
    exact w.keep q' (by rw [sa]; exact agree_write (by omega) hq')
  have tr (j : Reg) (hj : j ∉ TopSeek.scratch) : t.getReg j = u.getReg j := w.regs j hj
  have prev : (u.getReg .x16 - 32).toNat = listStart r (otherChild 1 (st 1)) + 32 * i := by
    rw [BitVec.toNat_sub, show (32 : Word).toNat = 32 from rfl, at43.cursor]
    have mb : listStart r (otherChild 1 (st 1)) + 32 * (i+1) < 2^64 := by omega
    omega
  have inDraw : InList t (drawChild 1 (st 1)) (u.getReg .x20) :=
    inList_of ht d2 d3 at43.drawn (by omega)
  have inOther : InList t (otherChild 1 (st 1)) (u.getReg .x16 - 32) :=
    inList_of ht o2 o3 prev (by omega)
  have sides : InList t 2 (t.getReg .x17) ∧ InList t 3 (t.getReg .x18) := by
    rw [x17, x18]
    rcases Nat.mod_two_eq_zero_or_one (st 1) with h | h
    · have z : (u.getReg .x14 != 0) = false := by
        have : u.getReg .x14 = 0 := by
          apply BitVec.eq_of_toNat_eq; rw [at43.side, h]; rfl
        rw [this]; rfl
      simp only [z, Bool.false_eq_true, if_false]
      have e1 : drawChild 1 (st 1) = 2 := by unfold drawChild; omega
      have e2 : otherChild 1 (st 1) = 3 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inDraw, inOther⟩
    · have z : (u.getReg .x14 != 0) = true := by
        have : u.getReg .x14 ≠ 0 := by
          intro e; have := congrArg BitVec.toNat e; rw [at43.side, h] at this
          exact absurd this (by decide)
        simpa using this
      simp only [z, if_true]
      have e1 : drawChild 1 (st 1) = 3 := by unfold drawChild; omega
      have e2 : otherChild 1 (st 1) = 2 := by unfold otherChild; omega
      rw [e1] at inDraw; rw [e2] at inOther
      exact ⟨inOther, inDraw⟩
  -- the root branch
  have x6 : u.getReg .x6 = frame 1 :=
    ((keep.regs .x6 (by decide)).trans (inv.regs .x6 (by decide))).trans inv.rootReg
  have rootEq : t.getReg .x4 = t.getReg .x6 := by
    rw [w.frame, at43.ptr, tr .x6 (by decide), x6]
  have br := root_branch tips (by rw [tpc, loc_pair]) rootEq
  let v := t.setPC (loc b 65 + 648)
  have x3 : u.getReg .x3 = 0xb2000 :=
    ((keep.regs .x3 (by decide)).trans (inv.regs .x3 (by decide))).trans ctrl
  have ne : (0xb2000 : Word) ≠ TopSeek.stateAddr u := by
    rw [sa]; intro e; apply free; exact .inr (.inl ⟨1, le_rfl, by decide, .inr (by rw [e]; rfl)⟩)
  have um : u.getMem 0xb2000 = s.getMem 0xb2000 := by simp only [MachineState.getMem, keep.mem]
  have mlink : t.getMem 0xb2000 = ra := by
    rw [w.keep _ ne, um, inv.heap.outside _ free, link]
  have vm : v.mem = t.mem := by
    show (t.setPC (loc b 65 + 648)).mem = t.mem
    simp only [MachineState.setPC]
  have n3 : Reg.x3 ∉ TopSeek.scratch := by decide
  have n7 : Reg.x7 ∉ TopSeek.scratch := by decide
  have n26 : Reg.x26 ∉ TopSeek.scratch := by decide
  have f1 : TopCall.Fits (t.getReg .x17) := fits_of_inList shape ht le_rfl (by norm_num) sides.1
  have f2 : TopCall.Fits (t.getReg .x18) := fits_of_inList shape ht (by norm_num) (by norm_num) sides.2
  have g (q : Reg) : v.getReg q = t.getReg q := MachineState.getReg_setPC
  have m7 : v.getReg .x7 = 0 := by
    rw [g, tr .x7 n7, keep.regs .x7 n7]; exact inv.mode
  have m26 : v.getReg .x26 = u.getReg .x26 := by rw [g, tr .x26 n26]
  have sv : TopCall.Saved v ra :=
    ⟨by rw [g, tr .x3 n3, x3], by rw [MachineState.getMem_setPC]; exact mlink⟩
  have l2 : InList v 2 (v.getReg .x17) := by rw [g]; exact inList_congr vm sides.1
  have l3 : InList v 3 (v.getReg .x18) := by rw [g]; exact inList_congr vm sides.2
  have p1 : TopCall.Fits (v.getReg .x17) := by rw [g]; exact f1
  have p2 : TopCall.Fits (v.getReg .x18) := by rw [g]; exact f2
  have kr : ∀ i ∈ kept, v.getReg i = r.getReg i := fun i hi => by
    rw [g, tr i (kept_safe hi), keep.regs i (kept_safe hi)]; exact inv.regs i hi
  have tags := matched.after at43.ptr (by decide) w x17 x18
    (by rw [prev]; omega) (by rw [at43.drawn]; have := shape.listLo _ d2 d3; omega)
  have result : Paired v := by
    rw [Paired,g,g]
    simpa only [Paired,TopSeek.label,TopSeek.word,MachineState.getMem,vm] using tags
  exact ⟨v, fun _ p => (p.write at43.ptr (by decide) w).read vm, run.trans br, result, ⟨hb, m7, m26, sv, l2, l3, p1, p2, rt.congr vm,
    ⟨_, ht.congr vm, (inv.joinsOk (fun k' e => by cases e; exact root)).root _,
      fun j hj => Function.update_of_ne (by omega) _ _⟩, kr⟩⟩

#print axioms Exit.root_offer_writes
end

section
open TopSeek (loc Kept)
variable {im : Image} {b rb ra : Word} {r s t v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem start_of_full_writes {hash : Hash} (batch : CodeAt im (loc b 159) TopBatch.code)
    (x28 : r.getReg .x28 = frame 823) {k : Nat}
    (inv : Inv b r M (.seek k) s c st cur) (keep : Kept s t) (pc : t.pc = loc b 159) :
    ∃ v, ExtendsWrites hash t v ∧ Steps im t 4 4 v ∧ Start b r M c st cur v := by
  have m7 : t.getReg .x7 = 0 := by rw [keep.regs .x7 (by decide)]; exact inv.mode
  obtain ⟨v, run, vpc, x4, x7, kp, mem⟩ := TopBatch.full batch pc m7
  refine ⟨v, fun _ p => p.read mem, run, start_of_transfer x28 inv.shape (inv.heap.congr keep.mem)
    (inv.joinsOk (fun _ e => by cases e)) (fun _ _ => rfl)
    (inv.records.congr keep.mem) ?_ (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [keep.regs i (kept_safe hi)]; exact inv.regs i hi

#print axioms start_of_full_writes
end

section
open TopSeek (loc Kept)
variable {im : Image} {b rb ra : Word} {r s t v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem start_of_restart_writes {hash : Hash} (batch : CodeAt im (loc b 159) TopBatch.code)
    (ret : TopCall.Code im rb) (hb : rb + 0x4b4 = loc b 159 + 4)
    (x28 : r.getReg .x28 = frame 823) (shape : Shape r M) {u : MachineState}
    (h : RootOffer b rb ra r M c st cur u t) (flag : u.getReg .x26 ≠ 0) :
    ∃ v, ExtendsWrites hash t v ∧ Steps im t 5 5 v ∧ Start b r M c st cur v := by
  have run := h.restart ret flag
  obtain ⟨cur', heap, jo, ag⟩ := h.heap
  let t' := t.setPC (rb + 0x4b4)
  have pc' : t'.pc = TopBatch.atPC (loc b 159) 1 := by
    show rb + 0x4b4 = _; rw [hb]; rfl
  obtain ⟨v, run2, vpc, x4, x7, kp, mem⟩ := TopBatch.restart batch pc'
  have g (q : Reg) : t'.getReg q = t.getReg q := MachineState.getReg_setPC
  have tm : t'.mem = t.mem := by show (t.setPC (rb + 0x4b4)).mem = t.mem; simp only [MachineState.setPC]
  refine ⟨v, fun _ p => p.read (mem.trans tm), run.trans run2, start_of_transfer x28 shape (heap.congr tm) jo ag (h.records.congr tm) ?_
    (by rw [vpc, seek_loc]) x4 x7 kp mem⟩
  intro i hi; rw [g]; exact h.regs i hi

#print axioms start_of_restart_writes
end

section
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

theorem Snap.insert_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (h : Snap b r M f c st cur q s) (lo : 412 ≤ f) (room : c f < cap f) (hash : Hash) :
    ∃ v o, ExtendsWrites hash s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c f + 93 ∧
      Snap b r M f (Function.update c f (c f + 1)) st cur q v := by
  obtain ⟨v, o, ext, seg, ho, vpc, vx4, hv, rv, vregs, keep⟩ :=
    tip_insert_one_writes seek tips twins h.heap h.shape h.records h.ports h.pc h.ptr h.x6 h.mode lo
      h.hi room hash
  have hf := h.hi
  have fN := frame_nat (j := f) (by omega)
  have lf := h.above f (by omega) hf
  have rd (x : Nat) (hx : x < 2^60) (nf : x - x % 8 ≠ 0x92000 + 64 * f) (np : 0x2060 ≤ x - x % 8)
      (nl : x - x % 8 < listStart q f ∨ listStart q f + 32 * cap f ≤ x - x % 8) :=
    read_keep (s := s) hf keep hx nf np nl
  have frameRead (j : Nat) (hj : j < 824) (d : Nat) (hd : 8 ≤ d) (hd2 : d < 64) :
      TopBatch.read v ((frame j).toNat + d) = TopBatch.read s ((frame j).toNat + d) := by
    rw [frame_nat (by omega)]
    apply rd _ (by omega) (by omega) (by omega) (.inl (by omega))
  have n7 : Reg.x7 ∉ storeScratch := by decide
  have n6 : Reg.x6 ∉ storeScratch := by decide
  refine ⟨v, o, ext, seg, ho, ⟨vpc, (vregs .x7 n7).trans h.mode, vx4, h.lo, hf, hv, h.shape, h.apart,
    h.top, h.above, ?_, ?_, ?_, rv, ?_, (vregs .x6 n6).trans h.x6, ?_, h.start, ?_⟩⟩
  · intro j j2 hj; rw [frameRead j hj 48 (by decide) (by decide)]; exact h.outW j j2 hj
  · intro j j2 hj
    have hj' : j < 824 := by omega
    rw [frameRead j hj' 52 (by decide) (by decide), frameRead j hj' 56 (by decide) (by decide)]
    exact h.fresh j j2 hj
  · intro j fj hj
    apply (h.done j fj hj).transport
    intro x hx
    have lj := h.above j (by omega) hj
    have ap := h.apart f j (by omega) fj hj
    have tj := h.top j (by omega) hj
    have aj := h.shape.listAlign j (by omega) hj
    have jN := frame_nat (j := j) (by omega)
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
    · exact frameRead j hj 44 (by decide) (by decide)
    · exact frameRead j hj 52 (by decide) (by decide)
    · unfold outStart
      apply rd _ (by omega) (by omega) (by omega) (.inr (by omega))
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.ports
    exact ⟨(vregs .x5 (by decide)).trans a1, (vregs .x10 (by decide)).trans a2,
      (vregs .x11 (by decide)).trans a3, (vregs .x12 (by decide)).trans a4,
      (vregs .x27 (by decide)).trans a5⟩
  · intro i hi; rw [vregs i (kept_store hi)]; exact h.regs i hi
  · rw [← h.link]
    apply keep
    · intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this
      simp at this; omega
    · unfold portArea; simp
    · unfold listArea; simp; omega

#print axioms Snap.insert_writes
end

section
open TopSeek (loc Kept)
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem finish_full_tip_writes {hash : Hash} (code : CodeAt im b TopSeek.code)
    (batch : CodeAt im (loc b 159) TopBatch.code)
    (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24) {k : Nat}
    (lo : 412 ≤ k) (hk : k < 824) (pc : s.pc = b) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) (x7 : s.getReg .x7 = 1) (full : c k = cap k)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k) :
    ∃ t u n, ExtendsWrites hash s u ∧ Steps im s (4 + n) (4 + n) u ∧ Kept s t ∧
      n = TopBatch.tipCost t (frame k).toNat (listStart r k) (c k) ∧
      TopBatch.FinishedTip (loc b 159) t u (frame k).toNat (listStart r k) (c k) (outStart r k) := by
  obtain ⟨t, run, keep, tpc, tx4⟩ := seek_full_any code heap shape (by omega) hk pc ptr x6 full
  have g (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, keep.mem]
  have ht := heap.congr keep.mem
  have tx6 : t.getReg .x6 = frame 1 := (keep.regs .x6 (by decide)).trans x6
  have tx7 : t.getReg .x7 = 1 := (keep.regs .x7 (by decide)).trans x7
  have tout : TopBatch.read t ((frame k).toNat + 48) = outStart r k := by
    unfold TopBatch.read MachineState.getWord32 at outEq ⊢
    simpa only [g] using outEq
  have tip := tip_facts ht shape top tout lo hk tx4 tx6
  obtain ⟨u, run2, fin⟩ := TopBatch.finish_tip batch tpc (by rw [tx7]; decide) tip
  have ext : ExtendsWrites hash s u := by
    intro a path
    have addr : (frame k).toNat = node k := frame_nat (by omega)
    rw [addr] at tip
    have fin' := fin
    rw [addr] at fin'
    exact (path.read keep.mem).tip (by omega) hk full.le tip fin'
  exact ⟨t, u, _, ext, run.trans run2, keep, rfl, fin⟩

#print axioms finish_full_tip_writes
end

section
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

theorem Snap.finish_writes {hash : Hash} (seek : CodeAt im b TopSeek.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (h : Snap b r M f c st cur q s) (lo : 412 ≤ f) (full : c f = cap f) :
    ∃ u n, ExtendsWrites hash s u ∧ Steps im s n n u ∧ n ≤ 25 + 13 * cap f ∧ Snap b r M (f-1) c st cur u u := by
  have hf := h.hi
  obtain ⟨t, u, n, ext, run, keep, hn, fin⟩ :=
    finish_full_tip_writes (hash := hash) seek batch h.heap h.shape h.top lo hf h.pc h.ptr h.x6 h.mode full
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
  refine ⟨u, 4 + n, ext, run, by omega, ⟨upc, umode, uptr, by omega, by omega, heapU, shapeU,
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

#print axioms Snap.finish_writes
end

section
variable {im : Image} {b : Word} {r : MachineState} {M : Nat → Nat}
variable {st : Nat → Nat} {cur : Nat → Word}

theorem Snap.tips_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code) (hash : Hash)
    (post : MachineState → Prop) (B K : Nat) (c₀ : Nat → Nat)
    {a : MachineState} (cont : ∀ c q u, Snap b r M 411 c st cur q u → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, 411 < j → j < 824 → c j = cap j) → BootEvents hash a u → LiveSegment im hash post u B K) :
    ∀ f c q s, Snap b r M f c st cur q s → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, f < j → j < 824 → c j = cap j) → BootEvents hash a s →
      LiveSegment im hash post s (tipBlocks f c + B) (tipPrice f c + K) := by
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
        (∀ j, j < 412 → c j = c₀ j) → (∀ j, f + 1 < j → j < 824 → c j = cap j) → BootEvents hash a s →
        LiveSegment im hash post s (tipBlocks (f+1) c + B) (tipPrice (f+1) c + K) from
      key _ c q s rfl h hc hfull
    intro d
    induction d with
    | zero =>
      intro c q s hd h hc hfull path
      have full : c (f+1) = cap (f+1) := by
        have := h.heap.bound (f+1) (by omega) h.hi; omega
      obtain ⟨u, n, ext, run, hn, h'⟩ := h.finish_writes (hash := hash) seek batch lo full
      rw [Nat.add_sub_cancel] at h'
      have tail := ihf c u u h' hc (fun j a b' => by
        by_cases e : j = f + 1
        · rw [e]; exact full
        · exact hfull j (by omega) b') (ext _ path)
      have e1 := tipSet_succ lo (fun j => cap j - c j)
      have e2 := tipSet_succ lo (fun j => recLeft (cap j) (c j) + 90)
      have c5 : cap (f+1) = 5 := cap_tip lo
      unfold tipBlocks tipPrice at tail ⊢
      rw [e1, e2]
      exact (LiveSegment.steps run tail).weaken (by omega) (by omega)
    | succ d ihd =>
      intro c q s hd h hc hfull path
      have room : c (f+1) < cap (f+1) := by omega
      obtain ⟨v, o, ext, seg, ho, h'⟩ := h.insert_writes seek tips twins lo room hash
      have tail := ihd _ q v (by rw [Function.update_self]; omega) h'
        (fun j hj => by rw [Function.update_of_ne (by omega)]; exact hc j hj)
        (fun j a b' => by rw [Function.update_of_ne (by omega)]; exact hfull j a b') (ext _ path)
      have e1 := sum_update' (tipSet (f+1)) (fun i x => cap i - x) c mem (c (f+1) + 1)
      have e2 := sum_update' (tipSet (f+1)) (fun i x => recLeft (cap i) x + 90) c mem (c (f+1) + 1)
      have r1 : recLeft (cap (f+1)) (c (f+1)) = recLeft (cap (f+1)) (c (f+1) + 1) + recCost (c (f+1)) := by
        unfold recLeft; rw [recSum_succ]; have := recSum_mono (Nat.succ_le_of_lt room)
        rw [recSum_succ] at this; omega
      unfold tipBlocks tipPrice at tail ⊢
      unfold recCost at r1
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)

#print axioms Snap.tips_writes
end

end Alias29.U2752.SignerLog.HT3Walk
