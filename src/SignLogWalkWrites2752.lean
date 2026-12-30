import SignLogBootEvents2752
import SignLogHT3WalkBudget2752
import SignLogTraversalBanks2752
import HT3FinalRoot2752
import HT3LaunchStatic2752

/-! Carry BootEvents alongside the actual HT3 execution.
See docs/reduction/SignLogWalkWrites2752.md. Event proofs below specialize
the corresponding HT3Walk constructions with an extra endpoint witness. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

#print axioms HT3.FixedBatch.Reports.endAt
#print axioms HT3.FixedBatch.Reports.before
#print axioms HT3.FixedBatch.begin_walk

def ExtendsWrites (s t : MachineState) : Prop :=
  ∀ a, BootEvents a s → BootEvents a t

theorem ExtendsWrites.trans {s t u : MachineState}
    (x : ExtendsWrites s t) (y : ExtendsWrites t u) : ExtendsWrites s u :=
  fun a p => y a (x a p)

#print axioms ExtendsWrites.trans

section
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem Inv.descend_writes (inv : Inv b r M (.seek k) s c st cur) (code : CodeAt im b TopSeek.code)
    (lo : 1 ≤ k) (hk : k < 412) (dem : cur k = 0) (room : 2 ≤ k → c k < cap k) :
    ∃ t n, ExtendsWrites s t ∧ Steps im s n n t ∧ n ≤ 18 ∧
      Inv b r M (.seek (drawChild k (st k))) t c st cur ∧
      mu r (.seek (drawChild k (st k))) c st cur + 18 = mu r (.seek k) c st cur := by
  have fk := frame_nat (j := k) (by omega)
  have ptr : s.getReg .x4 = frame k := inv.ptr
  have span : TopSeek.Span (frame k) 64 := by unfold TopSeek.Span; rw [fk]; unfold MEMORY_BYTES; omega
  have left : TopSeek.word s (frame k) 16 = frame (2*k) := by
    rw [word_lo s _ 16 rfl rfl, lo32,
      inv.heap.static inv.shape lo (by omega) 16 (by decide) (by decide) (by decide) (by decide)]
    have l := inv.shape.left k lo (by omega)
    rw [lo32, if_pos hk] at l; exact l
  have step := inv.heap.step k lo hk
  have cursor : TopSeek.word s (frame k) 28 = 0 := (inv.heap.cursor k lo hk).trans dem
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have stepMod : (BitVec.ofNat 64 (st k)).toNat % 2 = st k % 2 := by
    rw [BitVec.toNat_ofNat]
    by_cases h : st k < 2^64
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  -- the run
  obtain ⟨t, n, run, hn, tpc, x4t, keep⟩ :
      ∃ t n, Steps im s n n t ∧ n ≤ 18 ∧ t.pc = b ∧
        t.getReg .x4 = frame (drawChild k (st k)) ∧ TopSeek.Kept s t := by
    by_cases root : k = 1
    · subst root
      obtain ⟨t, run, tpc, x4t, keep⟩ := descend_root code inv.pc ptr x6 inv.mode span left step cursor
      refine ⟨t, 13, run, by decide, tpc, ?_, keep⟩
      rw [x4t, stepMod]; rfl
    · have nr : frame k ≠ s.getReg .x6 := by
        rw [x6]; intro e; have := congrArg BitVec.toNat e
        rw [fk, frame_nat (by decide)] at this; omega
      have space : (TopSeek.word s (frame k) 4).ult (TopSeek.word s (frame k) 8) = true := by
        have endN : (TopSeek.word s (frame k) 4).toNat = listStart r k + 32 * c k := by
          rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
            ← inv.heap.finish k (by omega) (by omega)]; rfl
        have limN : (TopSeek.word s (frame k) 8).toNat = listStart r k + 32 * cap k := by
          rw [word_lo s _ 8 rfl rfl, lo32,
            inv.heap.static inv.shape lo (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
          exact inv.shape.limit k (by omega) (by omega)
        simp only [BitVec.ult, decide_eq_true_eq]; rw [endN, limN]
        have := room (by omega); omega
      obtain ⟨t, run, tpc, x4t, keep⟩ :=
        descend_join code inv.pc ptr nr inv.mode (by omega) span space left step cursor
      refine ⟨t, 18, run, le_rfl, tpc, ?_, keep⟩
      rw [x4t, stepMod]; rfl
  have mem : t.mem = s.mem := keep.mem
  have hchild : drawChild k (st k) < 824 := by unfold drawChild; omega
  refine ⟨t, n, fun _ p => p.read mem, run, hn, ⟨inv.shape, inv.heap.congr mem, ?_, inv.rootReg, inv.ports, ?_, tpc, x4t,
    ⟨by simp only [Point.frame, drawChild]; omega, hchild, (fun _ h => by cases h)⟩, inv.path.child, ?_, inv.fresh,
    (fun j a b' _ => inv.joinOk j a b' (fun _ h => by cases h)), (fun _ h => by cases h),
    inv.records.of_mem mem⟩, ?_⟩
  · intro i hi; rw [keep.regs i (kept_safe hi)]; exact inv.regs i hi
  · rw [keep.regs .x7 (by decide)]; exact inv.mode
  · intro a ha
    rcases Anc.child lo ha with rfl | h
    · exact ⟨dem, room⟩
    · exact inv.above a h
  · have := seekCredit_child lo hk (st k % 2) (Nat.mod_lt _ (by decide))
    simp only [mu, credit, drawChild]
    omega

#print axioms Inv.descend_writes
end

section
variable {im : Image} {b : Word} {r s t u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem Inv.tip_writes (inv : Inv b r M (.seek k) s c st cur)
    (seek : CodeAt im b TopSeek.code) (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (lo : 412 ≤ k) (hk : k < 824) (room : c k < cap k) (hash : Hash) :
    ∃ v o, ExtendsWrites s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧
      Inv b r M (.resume k) v (Function.update c k (c k + 1)) st cur ∧
      o + mu r (.resume k) (Function.update c k (c k + 1)) st cur < mu r (.seek k) c st cur ∧
      1 + beta (Function.update c k (c k + 1)) = beta c := by
  have ports : TopHash.Ports s := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.ports
    exact ⟨(inv.regs .x5 (by decide)).trans a1, (inv.regs .x10 (by decide)).trans a2,
      (inv.regs .x11 (by decide)).trans a3, (inv.regs .x12 (by decide)).trans a4,
      (inv.regs .x27 (by decide)).trans a5⟩
  have ptr : s.getReg .x4 = frame k := inv.ptr
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    inv.heap.tip_inputs inv.shape ports ptr lo hk room
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, saved⟩ :=
    tip_event seek tips twins inv.pc nr inv.mode span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := inv.heap.after_store inv.shape ptr (by omega) hk room store
  have memKeep := store_mem inv.heap inv.shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  -- the parent received its drawn record
  have k2 : 2 ≤ k := by omega
  have parentAnc : Anc (k/2) k := ⟨1, le_rfl, by simp, by omega⟩
  obtain ⟨pcur, _⟩ := inv.above (k/2) parentAnc
  have pj := inv.joinOk (k/2) (by omega) (by omega) (fun _ h => by cases h)
  have child : k = drawChild (k/2) (st (k/2)) := by
    have := inv.path 0 (by simp only [Point.frame]; simp; omega)
    simpa [Point.frame] using this
  have ne1 : otherChild (k/2) (st (k/2)) ≠ k := by
    have hc := child; unfold drawChild at hc; unfold otherChild; omega
  have ext : ExtendsWrites s v := by
    intro a path
    refine path.put ptr (by omega) hk room ?_ store (.tip lo saved)
    rw [inv.heap.finish k (by omega) hk, inv.heap.start k (by omega) hk]
  refine ⟨v, 6 + (79 + kk), ext, run, by omega, ⟨inv.shape, hv, ?_, inv.rootReg, inv.ports, ?_, vpc,
    ?_, ⟨by simp only [Point.frame]; omega, hk, fun _ h => by cases h; exact k2⟩, inv.path, ?_, inv.fresh, ?_, ?_,
    ?_⟩, ?_, ?_⟩
  · intro i hi; rw [regs i (kept_store hi)]; exact inv.regs i hi
  · rw [regs .x7 (by decide)]; exact inv.mode
  · simp only [Point.frame]
    rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), x4t, ptr]
  · intro a ha
    simp only [Point.frame] at ha
    obtain ⟨hc, hr⟩ := inv.above a ha
    refine ⟨hc, fun h2 => ?_⟩
    have ne : a ≠ k := by
      obtain ⟨i, hi, eq, _⟩ := ha
      intro e; rw [e] at eq
      have : k / 2^i < k := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
      omega
    rw [Function.update_of_ne ne]; exact hr h2
  · intro j j1 j2 hj
    have h := inv.joinOk j j1 j2 (fun _ h => by cases h)
    have nj : j ≠ k/2 := hj k rfl
    have d1 : drawChild j (st j) ≠ k := by
      intro e; apply nj; unfold drawChild at e; omega
    have d2 : otherChild j (st j) ≠ k := by
      intro e; apply nj; unfold otherChild at e; omega
    exact ⟨by rw [Function.update_of_ne d2]; exact h.other,
      fun z => by rw [Function.update_of_ne d1]; exact h.drawn z,
      fun z => by rw [Function.update_of_ne d1]; exact h.suspended z⟩
  · intro k' hk'
    cases hk'
    refine ⟨by rw [Function.update_of_ne ne1]; exact pj.other, child, ?_, pcur⟩
    rw [Function.update_self]
    have := pj.drawn pcur
    rw [← child] at this
    omega
  · exact Records.after_tip inv.records inv.shape inv.heap hv lo hk memKeep
  · have e := recLeft_update c k2 hk room
    have cr : seekCredit k ≥ 50 := by unfold seekCredit; omega
    simp only [mu, credit, recCost] at e ⊢
    omega
  · have := beta_update c k2 hk room; omega

#print axioms Inv.tip_writes
end

section
variable {im : Image} {b : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem tip_insert_one_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (heap : Heap r s c st cur) (shape : Shape r M) (rec : Records s) (ports : TopHash.Ports s)
    {k : Nat} (pc : s.pc = b) (ptr : s.getReg .x4 = frame k) (x6 : s.getReg .x6 = frame 1)
    (x7 : s.getReg .x7 = 1) (lo : 412 ≤ k) (hk : k < 824) (room : c k < cap k) (hash : Hash) :
    ∃ v o, ExtendsWrites s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧ v.pc = b ∧
      v.getReg .x4 = frame k ∧ Heap r v (Function.update c k (c k + 1)) st cur ∧ Records v ∧
      (∀ i, i ∉ storeScratch → v.getReg i = s.getReg i) ∧
      (∀ q, q ≠ frame k → ¬ portArea q → ¬ listArea r k q → v.getMem q = s.getMem q) := by
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    heap.tip_inputs shape ports ptr lo hk room
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, saved⟩ :=
    tip_event_any seek tips twins pc nr span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := heap.after_store shape ptr (by omega) hk room store
  have memKeep := store_mem heap shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  have ext : ExtendsWrites s v := by
    intro a path
    refine path.put ptr (by omega) hk room ?_ store (.tip lo saved)
    rw [heap.finish k (by omega) hk, heap.start k (by omega) hk]
  refine ⟨v, 6 + (79 + kk), ext, run, by omega, ?_, ?_, hv,
    Records.after_tip rec shape heap hv lo hk memKeep, regs, memKeep⟩
  · rw [vpc, x7, target_one]
  · rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), x4t, ptr]

#print axioms tip_insert_one_writes
end

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x : Nat}

theorem Inv.advance_writes {p : Point} (inv : Inv b r M p s c st cur) (code : CodeAt im b TopSeek.code)
    {u : MachineState} (lo : 1 ≤ j) (hj : j < 412) (pc : u.pc = loc b 51)
    (keep : Kept s u) (x4 : u.getReg .x4 = frame j) (x13 : u.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) :
    ∃ t, ExtendsWrites s t ∧ Steps im u 4 4 t ∧ t.pc = b ∧ t.getReg .x4 = frame j ∧
      (∀ i ∈ kept, t.getReg i = s.getReg i) ∧ t.getReg .x7 = s.getReg .x7 ∧
      Heap r t c (Function.update st j (st j + 1)) (Function.update cur j 0) ∧ Records t := by
  have hu : Heap r u c st cur := inv.heap.congr keep.mem
  obtain ⟨t, run, tpc, w, _⟩ := TopSeek.advance code pc (by rw [x4]; exact frame_span (by omega))
  have ht := hu.after_advance x4 lo hj x13 small w
  have sa := stateAddr_frame (s := u) x4
  refine ⟨t, fun _ path => (path.read keep.mem).write x4 (by omega) w,
    run, tpc, by rw [w.frame, x4], fun i hi => ?_, ?_, ht, ?_⟩
  · rw [w.regs i (kept_safe hi), keep.regs i (kept_safe hi)]
  · rw [w.regs .x7 (by decide), keep.regs .x7 (by decide)]
  · apply Records.of_agree (inv.records.of_mem keep.mem) inv.shape hu
    intro q hq
    exact w.keep q (by rw [sa]; exact agree_write (by omega) hq)

#print axioms Inv.advance_writes
end

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x : Nat}

theorem Inv.resume_exhaust_writes (inv : Inv b r M (.resume k) s c st cur)
    (code : CodeAt im b TopSeek.code) {u : MachineState} {n : Nat}
    (t0 : MachineState) (run0 : Steps im s 6 6 t0) (keep0 : Kept s t0)
    (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (at24 : AtRange r t0 (k/2) (st (k/2)) 0) (hn : n = 11 + 4 * owed (st (k/2))) :
    ∃ v o, ExtendsWrites s v ∧ Steps im s o o v ∧
      Inv b r M (.seek (k/2)) v c (Function.update st (k/2) (st (k/2) + 1)) cur ∧
      o + mu r (.seek (k/2)) c (Function.update st (k/2) (st (k/2) + 1)) cur <
        mu r (.resume k) c st cur := by
  have k2 : 2 ≤ k := inv.range.2.2 k rfl
  have hk : k < 824 := inv.range.2.1
  have rcv := inv.received k rfl
  have o2 : 2 ≤ otherChild (k/2) (st (k/2)) := by unfold otherChild; omega
  have o3 : otherChild (k/2) (st (k/2)) < 824 := by unfold otherChild; omega
  have ocap := inv.heap.bound _ o2 o3
  have xlt : st (k/2) < stepCap (k/2) :=
    step_lt_cap (by omega) (by rw [← rcv.other]; exact ocap)
  have sc : stepCap (k/2) ≤ 2*7183+1 := by have := cap_small (2*(k/2)); unfold stepCap; omega
  have small : st (k/2) + 1 < 2^32 := by omega
  have kp : Kept s u := keep0.trans keep
  obtain ⟨v, ext, run2, vpc, x4v, regs, x7v, hv, recv⟩ :=
    inv.advance_writes code (j := k/2) (by omega) (by omega) pc kp (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) small
  have curj : cur (k/2) = 0 := rcv.fresh
  have hv' : Heap r v c (Function.update st (k/2) (st (k/2) + 1)) cur := by
    have e : Function.update cur (k/2) 0 = cur := by
      rw [← curj]; exact Function.update_eq_self _ _
    rwa [e] at hv
  refine ⟨v, 6 + n + 4, ext, (run0.trans run).trans run2, ⟨inv.shape, hv', ?_, inv.rootReg, inv.ports,
    ?_, vpc, x4v, ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega,
    (fun _ h => by cases h)⟩, ?_, ?_, ?_, ?_, (fun _ h => by cases h), recv⟩, ?_⟩
  · intro i hi; rw [regs i hi]; exact inv.regs i hi
  · rw [x7v]; exact inv.mode
  · exact (inv.path.parent).update _
  · intro a ha
    exact inv.above a ha.parent
  · by_cases h1 : k/2 = 1
    · rw [← h1]; exact curj
    · exact inv.fresh
  · intro j' j1 j2 _
    by_cases e : j' = k/2
    · subst e
      have rc : c (drawChild (k/2) (st (k/2))) = st (k/2) / 2 + 1 := by
        rw [← rcv.child]; exact rcv.count
      obtain ⟨a1, a2⟩ := advance_counts rcv.other rc
      refine ⟨by rw [Function.update_self]; exact a1, fun _ => by rw [Function.update_self]; exact a2,
        fun h => absurd curj h⟩
    · have h := inv.joinOk j' j1 j2 (fun _ hk' => by cases hk'; exact e)
      have hs : Function.update st (k/2) (st (k/2) + 1) j' = st j' := Function.update_of_ne e _ _
      exact ⟨by rw [hs]; exact h.other, fun z => by rw [hs]; exact h.drawn z,
        fun z => by rw [hs]; exact h.suspended z⟩
  · -- the measure
    have jm : k/2 ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e := sum_update joins (fun i z => joinCost r i z (cur i)) st jm (st (k/2) + 1)
    have ja := joinCost_advance (r := r) (by omega) xlt
    have cr := seekCredit_le (k/2)
    rw [curj] at e
    simp only [mu, credit] at e ⊢
    rw [hn]
    have ow : owed (st (k/2)) ≤ st (k/2) / 2 + 1 := by unfold owed; omega
    unfold stepCost at ja
    omega

#print axioms Inv.resume_exhaust_writes
end

section
open TopSeek (loc label Span Kept word)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x : Nat}

theorem Inv.live_exhaust_writes (inv : Inv b r M (.seek j) s c st cur)
    (code : CodeAt im b TopSeek.code) (lo : 2 ≤ j) (hj : j < 412) (live : cur j ≠ 0)
    {t0 : MachineState} (run0 : Steps im s 15 15 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 j (st j) (pos r j (st j) (cur j)))
    {n : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (hn : n = 11 + 4 * (owed (st j) - pos r j (st j) (cur j))) :
    ∃ v o, ExtendsWrites s v ∧ Steps im s o o v ∧
      Inv b r M (.seek j) v c (Function.update st j (st j + 1)) (Function.update cur j 0) ∧
      o + mu r (.seek j) c (Function.update st j (st j + 1)) (Function.update cur j 0) <
        mu r (.seek j) c st cur := by
  have ok := inv.joinOk j (by omega) hj (fun _ h => by cases h)
  obtain ⟨rc, _⟩ := ok.suspended live
  have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  have xlt : st j < stepCap j :=
    step_lt_cap hj (by rw [← ok.other]; exact inv.heap.bound _ o2 o3)
  have sc : stepCap j ≤ 2*7183+1 := by have := cap_small (2*j); unfold stepCap; omega
  have kp : Kept s u := keep0.trans keep
  obtain ⟨v, ext, run2, vpc, x4v, regs, x7v, hv, recv⟩ :=
    inv.advance_writes code (j := j) (by omega) hj pc kp (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) (by omega)
  refine ⟨v, 15 + n + 4, ext, (run0.trans run).trans run2, ⟨inv.shape, hv, ?_, inv.rootReg, inv.ports,
    ?_, vpc, x4v, ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega,
    (fun _ h => by cases h)⟩, ?_, ?_, ?_, ?_, (fun _ h => by cases h), recv⟩, ?_⟩
  · intro i hi; rw [regs i hi]; exact inv.regs i hi
  · rw [x7v]; exact inv.mode
  · exact inv.path.update _
  · intro a ha
    have ne : a ≠ j := ne_of_lt ha.lt
    obtain ⟨h1, h2⟩ := inv.above a ha
    exact ⟨by rw [Function.update_of_ne ne]; exact h1, h2⟩
  · rw [Function.update_of_ne (by omega)]; exact inv.fresh
  · intro j' j1 j2 _
    by_cases e : j' = j
    · subst e
      obtain ⟨a1, a2⟩ := advance_counts ok.other rc
      refine ⟨by rw [Function.update_self]; exact a1,
        fun _ => by rw [Function.update_self]; exact a2,
        fun h => absurd (by rw [Function.update_self]) h⟩
    · have h := inv.joinOk j' j1 j2 (fun _ h => by cases h)
      have hs : Function.update st j (st j + 1) j' = st j' := Function.update_of_ne e _ _
      have hc : Function.update cur j 0 j' = cur j' := Function.update_of_ne e _ _
      exact ⟨by rw [hs]; exact h.other, fun z => by rw [hs]; rw [hc] at z; exact h.drawn z,
        fun z => by rw [hs]; rw [hc] at z ⊢; exact h.suspended z⟩
  · have jm : j ∈ joins := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have e := sum_update' joins (fun i (z : Nat × Word) => joinCost r i z.1 z.2)
      (fun i => (st i, cur i)) jm (st j + 1, 0)
    have ja := joinCost_live (r := r) xlt live rfl
    have upd : ∀ i, (Function.update (fun i => (st i, cur i)) j (st j + 1, (0 : Word)) i) =
        (Function.update st j (st j + 1) i, Function.update cur j 0 i) := by
      intro i; by_cases h : i = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    simp only [upd] at e
    simp only [mu, credit] at e ⊢
    rw [hn]
    omega

#print axioms Inv.live_exhaust_writes
end

section
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x q : Nat}

theorem match_insert_writes (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (shape : Shape r M) (heap : Heap r u c st cur) (rec : Records u)
    (ports : TopHash.Ports u) (x6 : u.getReg .x6 = frame 1) (mode : u.getReg .x7 = 0)
    (pc : u.pc = loc b 43) (at43 : MatchAt r u j x q)
    (lo : 2 ≤ j) (hj : j < 412) (room : c j < cap j)
    (hd : x / 2 < c (drawChild j x)) (hq1 : 1 ≤ q) (hq : q ≤ c (otherChild j x)) (hash : Hash) :
    ∃ v kk, ExtendsWrites u v ∧ LiveSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c j + 8 ∧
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
  have ext : ExtendsWrites u v := by
    intro a path
    have pw := path.write at43.ptr (by omega) w
    refine pw.put ptrT lo (by omega) room ?_ store (.pair hj sides.1 sides.2 saved)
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
    (pc : u.pc = loc b 43) (at43 : MatchAt q u f x p)
    (lo : 2 ≤ f) (hf : f < 412) (room : c f < cap f)
    (hd : x / 2 < c (drawChild f x)) (hq1 : 1 ≤ p) (hq : p ≤ c (otherChild f x)) (hash : Hash) :
    ∃ v kk, ExtendsWrites u v ∧ LiveSegment im hash (Eq v) u 1 (5 + (60 + kk)) ∧ kk ≤ 7 * c f + 8 ∧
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
  have ext : ExtendsWrites u v := by
    intro a path
    have pw := path.write at43.ptr (by omega) w
    refine pw.put ptrT lo (by omega) room ?_ store (.pair hf sides.1 sides.2 saved)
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
    (x16 : (u.getReg .x16).toNat = listStart r (otherChild (k/2) (st (k/2))) + 32 * (0 + i + 1)) :
    ∃ v o, ExtendsWrites s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 89 + 7 * c (k/2) + 4 * (i + 1) ∧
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
      (by rw [kp.regs .x7 (by decide)]; exact inv.mode) pc at43 nonroot (by omega) room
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
    (x16 : (u.getReg .x16).toNat =
      listStart r (otherChild j (st j)) + 32 * (pos r j (st j) (cur j) + i + 1)) :
    ∃ v o, ExtendsWrites s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 98 + 7 * c j + 4 * (i + 1) ∧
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
      (by rw [kp.regs .x7 (by decide)]; exact inv.mode) pc at43 lo hj room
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
    {a : MachineState} (cont : ∀ t e bb, ExitR b r M t e bb → BootEvents a t → LiveSegment im hash post t (B + bb) (K + e)) :
    ∀ n (p : Point) (s : MachineState) (c st : Nat → Nat) (cur : Nat → Word),
      mu r p c st cur ≤ n → Inv b r M p s c st cur → BootEvents a s →
      LiveSegment im hash post s (beta c + B) (K + mu r p c st cur) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p s c st cur hmu inv path
  have next : ∀ (p' : Point) (s' : MachineState) (c' st' : Nat → Nat) (cur' : Nat → Word),
      mu r p' c' st' cur' < mu r p c st cur → Inv b r M p' s' c' st' cur' → BootEvents a s' →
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
        inv.descend_writes seekCode le_rfl (by decide) inv.fresh (fun h => absurd h (by decide))
      exact (LiveSegment.steps run (next _ t c st cur (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
    have k2 : 2 ≤ k := by omega
    have bnd := inv.heap.bound k k2 hk
    by_cases full : c k = cap k
    · obtain ⟨t, run, keep, tpc, x4⟩ := inv.seek_full_data seekCode k2 full
      have ex : ExitR b r M t (mu r (.seek k) c st cur - 4) (beta c) :=
        ⟨.seek k, s, c, st, cur, 4, inv, rfl, by omega, .inl ⟨k, rfl, k2, full, keep, tpc, x4, rfl⟩⟩
      exact (LiveSegment.steps run (cont t _ _ ex (path.read keep.mem))).weaken (by omega) (by omega)
    have room : c k < cap k := by omega
    by_cases tip : 412 ≤ k
    · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ := inv.tip_writes seekCode tips twins tip hk room hash
      have tail := next _ v _ st cur (by omega) inv' (ext _ path)
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)
    have hj : k < 412 := by omega
    by_cases dem : cur k = 0
    · obtain ⟨t, n', ext, run, hn', inv', hmu'⟩ :=
        inv.descend_writes seekCode k1 hj dem (fun _ => room)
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
      rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, _, _⟩
      · obtain ⟨v, o, ext, runv, inv', hmu'⟩ :=
          inv.live_exhaust_writes seekCode k2 hj dem run0 keep0 at24 run keep upc x4 x13 hn
        exact (LiveSegment.steps runv (next _ v c _ _ (by omega) inv' (ext _ path))).weaken le_rfl (by omega)
      · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ :=
          inv.live_match_writes seekCode tips twins hash k2 hj dem room run0 keep0 at24 run keep upc x4
            x14 x20 cur20 hi hn x16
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
    rcases out with ⟨upc, hn⟩ | ⟨upc, i, hi, hn, x16, _, _⟩
    · obtain ⟨v, o, ext, runv, inv', hmu'⟩ :=
        inv.resume_exhaust_writes seekCode t0 run0 keep0 run keep upc x4 x13 at24 (by rw [hn]; simp)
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
        refine (LiveSegment.steps run0 (LiveSegment.steps run (cont u _ _ ex (path.read (keep0.trans keep).mem)))).weaken
          (by omega) ?_
        omega
      · obtain ⟨v, o, ext, seg, ho, inv', hmu', hbeta⟩ :=
          inv.resume_match_writes seekCode tips twins hash (by omega) run0 keep0 at24 run keep upc x4
            x14 x20 cur20 (by omega) (by omega) x16
        have tail := next _ v _ st _ (by omega) inv' (ext _ path)
        exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)

#print axioms Inv.run_cont_writes
end

section
open TopSeek (loc Span Kept)
variable {im : Image} {b rb ra : Word} {r s u : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Exit.root_offer_writes (seekCode : CodeAt im b TopSeek.code)
    (tips : CodeAt im (loc b 65) TopHash.code) (hb : loc b 65 + 648 = rb + 0x5c0)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    {k : Nat} {i : Nat}
    (inv : Inv b r M (.resume k) s c st cur) (root : k / 2 = 1) (keep : Kept s u)
    (pc : u.pc = loc b 43) (at43 : MatchAt r u 1 (st 1) (i+1)) (hi : i < owed (st 1)) :
    ∃ v, ExtendsWrites u v ∧ Steps im u 6 6 v ∧ RootOffer b rb ra r M c st cur u v := by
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
  exact ⟨v, fun _ p => (p.write at43.ptr (by decide) w).read vm, run.trans br, ⟨hb, m7, m26, sv, l2, l3, p1, p2, rt.congr vm,
    ⟨_, ht.congr vm, (inv.joinsOk (fun k' e => by cases e; exact root)).root _,
      fun j hj => Function.update_of_ne (by omega) _ _⟩, kr⟩⟩

#print axioms Exit.root_offer_writes
end

section
open TopSeek (loc Kept)
variable {im : Image} {b rb ra : Word} {r s t v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem start_of_full_writes (batch : CodeAt im (loc b 159) TopBatch.code)
    (x28 : r.getReg .x28 = frame 823) {k : Nat}
    (inv : Inv b r M (.seek k) s c st cur) (keep : Kept s t) (pc : t.pc = loc b 159) :
    ∃ v, ExtendsWrites t v ∧ Steps im t 4 4 v ∧ Start b r M c st cur v := by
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

theorem start_of_restart_writes (batch : CodeAt im (loc b 159) TopBatch.code)
    (ret : TopCall.Code im rb) (hb : rb + 0x4b4 = loc b 159 + 4)
    (x28 : r.getReg .x28 = frame 823) (shape : Shape r M) {u : MachineState}
    (h : RootOffer b rb ra r M c st cur u t) (flag : u.getReg .x26 ≠ 0) :
    ∃ v, ExtendsWrites t v ∧ Steps im t 5 5 v ∧ Start b r M c st cur v := by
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
    ∃ v o, ExtendsWrites s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c f + 93 ∧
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

theorem finish_full_tip_writes (code : CodeAt im b TopSeek.code)
    (batch : CodeAt im (loc b 159) TopBatch.code)
    (heap : Heap r s c st cur) (shape : Shape r M)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart r j + 72 * cap j ≤ 2^24) {k : Nat}
    (lo : 412 ≤ k) (hk : k < 824) (pc : s.pc = b) (ptr : s.getReg .x4 = frame k)
    (x6 : s.getReg .x6 = frame 1) (x7 : s.getReg .x7 = 1) (full : c k = cap k)
    (outEq : TopBatch.read s ((frame k).toNat + 48) = outStart r k) :
    ∃ t u n, ExtendsWrites s u ∧ Steps im s (4 + n) (4 + n) u ∧ Kept s t ∧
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
  have ext : ExtendsWrites s u := by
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

theorem Snap.finish_writes (seek : CodeAt im b TopSeek.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (h : Snap b r M f c st cur q s) (lo : 412 ≤ f) (full : c f = cap f) :
    ∃ u n, ExtendsWrites s u ∧ Steps im s n n u ∧ n ≤ 25 + 13 * cap f ∧ Snap b r M (f-1) c st cur u u := by
  have hf := h.hi
  obtain ⟨t, u, n, ext, run, keep, hn, fin⟩ :=
    finish_full_tip_writes seek batch h.heap h.shape h.top lo hf h.pc h.ptr h.x6 h.mode full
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
      (∀ j, 411 < j → j < 824 → c j = cap j) → BootEvents a u → LiveSegment im hash post u B K) :
    ∀ f c q s, Snap b r M f c st cur q s → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, f < j → j < 824 → c j = cap j) → BootEvents a s →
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
        (∀ j, j < 412 → c j = c₀ j) → (∀ j, f + 1 < j → j < 824 → c j = cap j) → BootEvents a s →
        LiveSegment im hash post s (tipBlocks (f+1) c + B) (tipPrice (f+1) c + K) from
      key _ c q s rfl h hc hfull
    intro d
    induction d with
    | zero =>
      intro c q s hd h hc hfull path
      have full : c (f+1) = cap (f+1) := by
        have := h.heap.bound (f+1) (by omega) h.hi; omega
      obtain ⟨u, n, ext, run, hn, h'⟩ := h.finish_writes seek batch lo full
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

section
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.full_writes (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (isFull : c f = cap f) :
    ∃ t, ExtendsWrites s t ∧ Steps im s 4 4 t ∧ JAt b r M (loc b 159) f c st cur q t := by
  have fw := h.words
  have rootF : TopSeek.root s = false := by
    rw [TopSeek.root, h.ptr]; simpa using fw.nr
  have fullT : TopSeek.full s = true := by
    unfold TopSeek.full TopSeek.field; rw [h.ptr]
    simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [fw.endN, fw.limN, isFull]; omega
  obtain ⟨t, run, tpc, x4, keep⟩ := TopSeek.seek code h.pc (by rw [h.ptr]; exact fw.span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullT, Bool.false_eq_true, if_false,
    if_true] at run tpc
  exact ⟨t, fun _ p => p.read keep.mem, run, h.kept_move keep tpc (x4.trans h.ptr)⟩

#print axioms JAt.full_writes
end

section
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.fresh_writes (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (fresh : cur f = 0) :
    (c (2*f) + c (2*f+1) ≤ st f ∧ ∃ t, ExtendsWrites s t ∧ Steps im s 25 25 t ∧ JAt b r M (loc b 159) f c st cur q t) ∨
    (st f < c (2*f) + c (2*f+1) ∧ ∃ u, Steps im s 26 26 u ∧ u.pc = loc b 24 ∧ Kept s u ∧
      AtRange q u f (st f) 0) := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (frame f) 4).ult (word s (frame f) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [fw.endN, fw.limN]; omega
  obtain ⟨a, run, apc, keepA, x4, x9, x8, x13, x14⟩ :=
    fresh_dispatch code h.pc h.ptr fw.nr (by omega) fw.span space fw.left
      (by rw [fw.cursor, fresh]) (by rw [h.mode]; decide)
  have regs := drawRegs_of fw hf x9 x8 x13 x14
  have d3 : drawChild f (st f) < 824 := by unfold drawChild; omega
  have o3 : otherChild f (st f) < 824 := by unfold otherChild; omega
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have sok := h.stepOk f (by omega) le_rfl
  have di := done_iff h.heap h.mem h.shape h.top keepA.mem (by omega) hf regs (by omega)
  obtain ⟨t, run2, tpc, row, x16, _⟩ :=
    TopSeek.batch_draw code apc (by rw [regs.partner]; exact frame_span o3)
      (by rw [regs.drawn]; exact frame_span d3)
  by_cases dn : TopSeek.done a = true
  · rw [if_pos dn] at run2 tpc
    refine .inl ⟨di.mp dn, t, fun _ p => p.read (keepA.trans row.toKept).mem,
      run.trans run2, h.kept_move (keepA.trans row.toKept) tpc ?_⟩
    rw [row.frame, x4]
  · rw [if_neg dn] at run2 tpc
    refine .inr ⟨by have := mt di.mpr dn; omega, t, run.trans run2, tpc, keepA.trans row.toKept,
      ⟨by rw [row.frame, x4], by rw [row.draw]; exact regs.drawn,
        by rw [row.other]; exact regs.partner, by rw [row.step]; exact regs.step,
        by rw [row.side]; exact regs.side, ?_⟩⟩
    have o2 : f < otherChild f (st f) := by unfold otherChild; omega
    rw [x16, start_nat h.heap h.mem h.shape h.top keepA.mem regs.partner o2 o3]; ring

#print axioms JAt.fresh_writes
end

section
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.advance_writes (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (pc : u.pc = loc b 51) (keep : Kept s u) (x4 : u.getReg .x4 = frame f)
    (x13 : u.getReg .x13 = BitVec.ofNat 64 (st f)) (lt : st f < stepCap f) :
    ∃ t, ExtendsWrites s t ∧ Steps im u 4 4 t ∧
      JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t := by
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have hu := h.heap.congr keep.mem
  obtain ⟨t, run, tpc, w, _⟩ := TopSeek.advance code pc (by rw [x4]; exact frame_span (by omega))
  have ht := hu.after_advance x4 (by omega) hf x13 (by omega) w
  have sa := stateAddr_frame (s := u) x4
  have keepT : LazyKeep q s t f := fun a _ h24 _ _ => by
    rw [w.keep a (by rw [sa]; exact h24)]; simp only [MachineState.getMem, keep.mem]
  refine ⟨t, fun _ p => (p.read keep.mem).write x4 (by omega) w,
    run, h.move tpc ht keepT (fun i hi => ?_) ?_ (by rw [w.frame, x4]) (fun _ _ => rfl)
    (fun j a b' => ?_) (fun j a b' => ?_) (fun j e => Function.update_of_ne e _ _)
    (fun j e => Function.update_of_ne e _ _)⟩
  · rw [w.regs i (kept_safe (jkept_kept i hi)), keep.regs i (kept_safe (jkept_kept i hi))]
  · rw [w.regs .x7 (by decide), keep.regs .x7 (by decide)]
  · by_cases e : j = f
    · subst e; rw [Function.update_self]; omega
    · rw [Function.update_of_ne e]; exact h.stepOk j a b'
  · by_cases e : j = f
    · subst e; intro hy; rw [Function.update_self] at hy; exact absurd rfl hy
    · exact curOk_other (f := f) (h.curOk j a b') (by omega) (fun _ _ => le_rfl) (fun _ _ => rfl)
        (Function.update_of_ne e _ _) (Function.update_of_ne e _ _)

#print axioms JAt.advance_writes
end

section
open TopSeek (loc Span Kept word label)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.range_writes (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (h : JAt b r M b f c st cur q s) (keep : Kept s u) (pc : u.pc = loc b 24)
    {p₀ : Nat} (at24 : AtRange q u f (st f) p₀) (lt : st f < stepCap f)
    (hp : p₀ ≤ owed (st f)) (hc : p₀ ≤ c (otherChild f (st f))) (room : c f < cap f)
    (hash : Hash) :
    (∃ t n, ExtendsWrites s t ∧ Steps im u n n t ∧
        n ≤ 25 + 4 * (min (owed (st f)) (c (otherChild f (st f))) - p₀) ∧
        JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t) ∨
    (∃ v i kk n, ExtendsWrites s v ∧ p₀ + i < min (owed (st f)) (c (otherChild f (st f))) ∧ n ≤ 15 + 4 * (i + 1) ∧
        LiveSegment im hash (Eq v) u 1 (n + (5 + (60 + kk))) ∧
        kk ≤ 7 * c f + 8 ∧
        ∃ y : Word, y.toNat = listStart q (otherChild f (st f)) + 32 * (p₀ + i + 1) ∧
        JAt b r M b f (Function.update c f (c f + 1)) st (Function.update cur f y) q v) := by
  have lo := h.lo; have hf := h.hi
  set x := st f with hx
  have hu := h.kept_move keep pc at24.ptr
  have regs : DrawRegs u f x := ⟨at24.drawn, at24.partner, at24.step, at24.side⟩
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have small : x < 2^32 := by omega
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have mode : u.getReg .x7 ≠ 0 := by rw [hu.mode]; decide
  have pS : Span (u.getReg .x8) 64 := by rw [at24.partner]; exact frame_span o3
  have dS : Span (u.getReg .x9) 64 := by rw [at24.drawn]; exact frame_span d3
  have oSh := hu.shape
  have olo := oSh.listLo _ (by omega) o3
  have otop := oSh.listTop _ (by omega) o3
  have dlo := oSh.listLo _ (by omega) d3
  have dtop := oSh.listTop _ (by omega) d3
  have oal := oSh.listAlign _ (by omega) o3
  have dal := oSh.listAlign _ (by omega) d3
  have ocap := hu.mem.bound _ o2 o3
  have dcap := hu.mem.bound _ d2 d3
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have um : u.mem = u.mem := rfl
  have li := long_iff hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small
  have curN := current_nat hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small
  by_cases lg : TopSeek.long u = true
  · -- the drawn child has no record at x / 2: advance
    obtain ⟨t, run, tpc, keepT, x4, x13⟩ := draw_long code pc mode pS dS lg
    obtain ⟨w, ext, run2, hw⟩ := h.advance_writes code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) lt
    exact .inl ⟨w, 11 + 4, ext, run.trans run2, by omega, hw⟩
  · have short : TopSeek.long u = false := Bool.eq_false_iff.mpr lg
    have hd : x / 2 < c (drawChild f x) := by have := mt li.mpr lg; omega
    have cl := clipped_nat hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small mode short
    have slotN (i : Nat) (hi : p₀ + i ≤ min (owed x) (c (otherChild f x))) :
        (u.getReg .x16 + BitVec.ofNat 64 (32*i)).toNat =
          listStart q (otherChild f x) + 32 * (p₀ + i) := by
      rw [BitVec.toNat_add, at24.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32*i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨t, k, run, keepT, rc, x4, x13, x14, x20, out⟩ :=
      draw_scan_one code pc mode pS dS short (by unfold Span; rw [curN]; omega) (min (owed x) (c (otherChild f x)) - p₀)
        (by rw [cl, at24.cursor]; omega)
        (fun i hi => by unfold Span; rw [slotN i (by omega)]; omega)
    rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16, _, _⟩
    · obtain ⟨w, ext, run2, hw⟩ := h.advance_writes code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
        (by rw [x13, at24.step]) lt
      exact .inl ⟨w, _, ext, run.trans run2, by omega, hw⟩
    · have ht := hu.kept_move keepT tpc (x4.trans at24.ptr)
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      have hmo := Nat.min_le_left (owed x) (c (otherChild f x))
      have hmc := Nat.min_le_right (owed x) (c (otherChild f x))
      have at43 : MatchAt q t f x (p₀ + i + 1) :=
        ⟨x4.trans at24.ptr, by rw [x14]; exact at24.side,
          by rw [x16, slotN (i+1) (by omega)]; ring, by rw [x20, curN]⟩
      obtain ⟨v, kk, ext, seg, hkk, vpc, vptr, vregs, vheap, vkeep⟩ :=
        match_one_writes code tips twins ht.shape ht.heap ht.mem ht.top ht.portsS ht.x6 ht.mode tpc at43
          lo hf room hd (by omega) (by omega) hash
      have x16N : (t.getReg .x16).toNat = listStart q (otherChild f x) + 32 * (p₀ + i + 1) :=
        at43.cursor
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      refine .inr ⟨v, i, kk, _, fun a p => ext a (p.read (keep.trans keepT).mem),
        hmi, by omega, LiveSegment.steps run seg, hkk, t.getReg .x16,
        x16N, ?_⟩
      · refine h.move (vpc) vheap ((LazyKeep.of_mem (keep.trans keepT).mem).trans vkeep)
          (fun j hj => by
            have hk := jkept_kept j hj
            rw [vregs j (kept_store hk) (kept_safe hk), keepT.regs j (kept_safe hk),
              keep.regs j (kept_safe hk)])
          (by rw [vregs .x7 (by decide) (by decide), keepT.regs .x7 (by decide),
            keep.regs .x7 (by decide)])
          vptr (fun j hj => Function.update_of_ne (by omega) _ _) h.stepOk (fun j a b' => ?_)
          (fun _ _ => rfl) (fun j e => Function.update_of_ne e _ _)
        by_cases e : j = f
        · rw [e]
          intro _
          rw [← hx]
          refine ⟨lt, p₀ + i + 1, by omega, by omega, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega)]; omega
          · rw [Function.update_self, ← h.start _ (by omega) o3]; exact x16N
        · exact curOk_other (f := f) (h.curOk j a b') (by omega)
            (fun k _ => by by_cases ek : k = f
                           · subst ek; rw [Function.update_self]; omega
                           · rw [Function.update_of_ne ek])
            (fun k hk => Function.update_of_ne (by omega) _ _) rfl (Function.update_of_ne e _ _)

#print axioms JAt.range_writes
end

section
open TopSeek (loc)
def LazyWrites (im : Image) (hash : Hash) (b : Word) (r : MachineState) (M : Nat → Nat) (f : Nat)
    (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState) : Prop :=
  ∃ t c' st' cur' B O, ExtendsWrites s t ∧ LiveSegment im hash (Eq t) s B O ∧ B + c f ≤ c' f ∧
    O + jPot r f c' st' cur' ≤ jPot r f c st cur + 25 ∧
    JAt b r M (loc b 159) f c' st' cur' q t ∧
    (∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) ∧
    (c' f = cap f ∨ (cur' f = 0 ∧ c (2*f) + c (2*f+1) ≤ st' f))
end

section
open TopSeek (loc Span Kept)
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

theorem LazyWrites.cons {hash : Hash} {c st c₁ st₁ : Nat → Nat} {cur cur₁ : Nat → Word} {u : MachineState}
    {B₀ O₀ : Nat} (ext : ExtendsWrites s u) (seg : LiveSegment im hash (Eq u) s B₀ O₀) (hb : B₀ + c f ≤ c₁ f)
    (ho : O₀ + jPot r f c₁ st₁ cur₁ ≤ jPot r f c st cur)
    (same : ∀ j, j ≠ f → c₁ j = c j ∧ st₁ j = st j ∧ cur₁ j = cur j)
    (tail : LazyWrites im hash b r M f c₁ st₁ cur₁ q u) : LazyWrites im hash b r M f c st cur q s := by
  obtain ⟨t, c', st', cur', B, O, ex2, seg2, hb2, ho2, ht, same2, fin⟩ := tail
  have := ht.lo
  have k1 := same (2*f) (by omega)
  have k2 := same (2*f+1) (by omega)
  refine ⟨t, c', st', cur', B₀ + B, O₀ + O, ext.trans ex2, seg.bind (fun v e => e ▸ seg2), by omega, by omega, ht,
    fun j hj => ⟨(same2 j hj).1.trans (same j hj).1, (same2 j hj).2.1.trans (same j hj).2.1,
      (same2 j hj).2.2.trans (same j hj).2.2⟩, ?_⟩
  rcases fin with e | ⟨e1, e2⟩
  · exact .inl e
  · exact .inr ⟨e1, by rw [← k1.1, ← k2.1]; exact e2⟩

#print axioms LazyWrites.cons
end

section
open TopSeek (loc Span Kept)
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

theorem LazyWrites.stop {hash : Hash} {c st : Nat → Nat} {cur : Nat → Word} {t : MachineState} {n : Nat}
    (ext : ExtendsWrites s t) (run : Steps im s n n t) (hn : n ≤ 25) (ht : JAt b r M (loc b 159) f c st cur q t)
    (fin : c f = cap f ∨ (cur f = 0 ∧ c (2*f) + c (2*f+1) ≤ st f)) :
    LazyWrites im hash b r M f c st cur q s :=
  ⟨t, c, st, cur, 0, n, ext, LiveSegment.steps run (.next rfl), by omega, by omega, ht,
    fun _ _ => ⟨rfl, rfl, rfl⟩, fin⟩

#print axioms LazyWrites.stop
end

section
open TopSeek (loc Span Kept)
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

theorem JAt.lazy_writes (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash) :
    ∀ n (c st : Nat → Nat) (cur : Nat → Word) (s : MachineState), jPot r f c st cur = n →
      JAt b r M b f c st cur q s → LazyWrites im hash b r M f c st cur q s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c st cur s hn h
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have o3 : otherChild f (st f) < 824 := by unfold otherChild; omega
  have o2 : 1 ≤ otherChild f (st f) := by unfold otherChild; omega
  have sib := cap_sibling hf
  by_cases full : c f = cap f
  · obtain ⟨t, ext, run, ht⟩ := h.full_writes code full
    exact LazyWrites.stop ext run (by omega) ht (.inl full)
  have room : c f < cap f := by omega
  have rl := recLeft_step room
  unfold recCost at rl
  have ow := owed_le (st f)
  have upd_same (c' : Nat → Nat) (st' : Nat → Nat) (cur' : Nat → Word) (v : Nat) (y : Word)
      (e1 : c' = Function.update c f v ∨ c' = c) (e2 : st' = Function.update st f (st f + 1) ∨ st' = st)
      (e3 : cur' = Function.update cur f y) :
      ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j := by
    intro j hj
    refine ⟨?_, ?_, ?_⟩
    · rcases e1 with e | e <;> rw [e]; rw [Function.update_of_ne hj]
    · rcases e2 with e | e <;> rw [e]; rw [Function.update_of_ne hj]
    · rw [e3, Function.update_of_ne hj]
  by_cases fresh : cur f = 0
  · rcases h.fresh_writes code room fresh with ⟨dn, t, ext, run, ht⟩ | ⟨nd, u, run, upc, keep, at24⟩
    · exact LazyWrites.stop ext run (by omega) ht (.inr ⟨fresh, dn⟩)
    have lt : st f < stepCap f := by
      have := h.mem.bound (2*f) (by omega) (by omega)
      have := h.mem.bound (2*f+1) (by omega) (by omega)
      unfold stepCap; omega
    have jc : joinCost r f (st f) (cur f) = joinCost r f (st f) 0 := by rw [fresh]
    rcases h.range_writes code tips twins keep upc at24 lt (Nat.zero_le _) (Nat.zero_le _) room hash with
      ⟨t, k, ext, run2, hk, ht⟩ | ⟨v, i, kk, m, ext, hi, hm, seg, hkk, y, yN, hv⟩
    · -- exhausted
      have adv := joinCost_advance (r := r) hf lt
      unfold stepCost at adv
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 26 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self, jc]; omega
      exact LazyWrites.cons ext (LiveSegment.steps (run.trans run2) (.next rfl)) (by omega)
        (by omega) (upd_same _ _ _ 0 0 (.inr rfl) (.inl rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl ht)
    · -- a hit at partner i+1
      have yN' : y.toNat = listStart r (otherChild f (st f)) + 32 * (i + 1) := by
        rw [yN, h.start _ o2 o3]; ring
      have y0 : y ≠ 0 := by
        intro e; rw [e, show (0 : Word).toNat = 0 from rfl] at yN; have := h.above _ (by omega) o3; omega
      have sus := joinCost_suspend (r := r) lt y0 (pos_of yN')
      unfold stepCost at sus
      have pot : jPot r f (Function.update c f (c f + 1)) st (Function.update cur f y) +
          (26 + (m + (5 + (60 + kk)))) < jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self, jc]
        have : owed (st f) - (i + 1) ≤ owed (st f) := Nat.sub_le _ _
        omega
      refine LazyWrites.cons ext (LiveSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)
  · obtain ⟨u, i, run, upc, keep, at24, i1, i2, i3, lt, hp⟩ := h.live code room fresh
    rcases h.range_writes code tips twins keep upc at24 lt i2 i3 room hash with
      ⟨t, k, ext, run2, hk, ht⟩ | ⟨v, i', kk, m, ext, hi, hm, seg, hkk, y, yN, hv⟩
    · have lv := joinCost_live (r := r) lt fresh hp
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 15 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self]; omega
      exact LazyWrites.cons ext (LiveSegment.steps (run.trans run2) (.next rfl)) (by omega)
        (by omega) (upd_same _ _ _ 0 0 (.inr rfl) (.inl rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl ht)
    · have yN' : y.toNat = listStart r (otherChild f (st f)) + 32 * (i + i' + 1) := by
        rw [yN, h.start _ o2 o3]
      have y0 : y ≠ 0 := by
        intro e; rw [e, show (0 : Word).toNat = 0 from rfl] at yN; have := h.above _ (by omega) o3; omega
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have mv := joinCost_move (r := r) (x := st f) fresh y0 hp (pos_of yN') (by omega) (by omega)
      have pot : jPot r f (Function.update c f (c f + 1)) st (Function.update cur f y) +
          (15 + (m + (5 + (60 + kk)))) < jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self]; omega
      refine LazyWrites.cons ext (LiveSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)

#print axioms JAt.lazy_writes
end

section
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.combine_writes (code : HT3.Matched.Blocks im rb)
    (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M (TopSeek.loc b 159) f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t B O, ExtendsWrites s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ cap f ∧ O ≤ combinePrice f ∧
      JAt b r M b (f-1) c st cur t t := by
  have hf := h.hi
  obtain ⟨g, gf, ga, gr, gd, gc, kids, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := by rw [h.pc, hloc]
  obtain ⟨t, ys, cc, o, bt, _, cyc, seg⟩ := HT3.FixedBatch.batchLive code pc inp hash
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have sib := cap_sibling hf
  have seekEq : TopBatch.seek (TopCombine.loc rb 300) = b := by rw [← hloc, seek_loc]
  have ext : ExtendsWrites s t := by
    intro a path
    exact path.batch (j := f) h.lo hf (gf.trans (frame_nat (by omega)))
      (kids.trans (frame_nat (by omega))) gc (gr.le.trans bnd) code pc inp bt
  refine ⟨t, cc.blocks, o, ext, seg, by omega, ?_, h.after f3 gf ga gr gd gc bt seekEq⟩
  have s1 : HT3.Loop.setup g ≤ 11 := by unfold HT3.Loop.setup; split_ifs <;> omega
  have s2 : HT3.Loop.comparisons g ≤ (cap (2*f) + 1) * cap (2*f) := by
    unfold HT3.Loop.comparisons
    exact Nat.mul_le_mul (by omega) (by omega)
  have s3 : (7 * g.r + 16) * ys.length ≤ (7 * cap f + 16) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  have s4 : (7 * (g.r + g.cap) + 47) * cc.blocks ≤ (14 * cap f + 47) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold combinePrice
  omega

#print axioms JAt.combine_writes
end

section
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.frame_writes (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M b f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t c' st' cur' q' B O, ExtendsWrites s t ∧ LiveSegment im hash (Eq t) s B O ∧ B + c f ≤ 2 * cap f ∧
      O ≤ jPot r f c st cur + 25 + combinePrice f ∧
      JAt b r M b (f-1) c' st' cur' q' t ∧
      ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j := by
  obtain ⟨u, c', st', cur', B₁, O₁, ex1, seg₁, hb₁, ho₁, hu, same, _⟩ :=
    JAt.lazy_writes code tips twins hash _ c st cur s rfl h
  obtain ⟨t, B₂, O₂, ex2, seg₂, hb₂, ho₂, ht⟩ := hu.combine_writes comb hloc f3 hash
  have bnd := hu.heap.bound f (by have := hu.lo; omega) le_rfl (by have := hu.hi; omega)
  refine ⟨t, c', st', cur', t, B₁ + B₂, O₁ + O₂, ex1.trans ex2, seg₁.bind (fun v e => e ▸ seg₂), by omega,
    by omega, ht, same⟩

#print axioms JAt.frame_writes
end

section
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.down_writes (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) :
    ∀ d f (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState), f = 5 + d →
      JAt b r M b f c st cur q s →
      ∃ t c' st' cur' q' B O, ExtendsWrites s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ downBlocks f c ∧
        O ≤ downPrice r f c st cur ∧ JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
        (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5)) := by
  intro d
  induction d with
  | zero =>
    intro f c st cur q s hf h
    obtain rfl : f = 5 := by omega
    obtain ⟨t, c', st', cur', B, O, ext, seg, hb, ho, ht, same, fin⟩ :=
      JAt.lazy_writes code tips twins hash _ c st cur s rfl h
    rw [← (same 10 (by omega)).1, ← (same 11 (by omega)).1] at fin
    have bnd := ht.heap.bound 5 (by omega) le_rfl (by omega)
    refine ⟨t, c', st', cur', q, B, O, ext, seg, ?_, ?_, ht, fin⟩
    · unfold downBlocks; simp; omega
    · unfold downPrice; simp; omega
  | succ d ih =>
    intro f c st cur q s hf h
    obtain ⟨u, c', st', cur', q', B₁, O₁, ex1, seg₁, hb₁, ho₁, hu, same⟩ :=
      h.frame_writes code tips twins comb hloc (by omega) hash
    obtain ⟨t, c'', st'', cur'', q'', B₂, O₂, ex2, seg₂, hb₂, ho₂, ht, fin⟩ :=
      ih (f-1) c' st' cur' q' u (by omega) hu
    have pc := downPrice_congr (r := r) same (by omega)
    have sp : downPrice r f c st cur = downPrice r (f-1) c st cur +
        (jPot r f c st cur + 25 + combinePrice f) := by
      unfold downPrice
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    have bc := downBlocks_congr (f := f-1) (c := c) (c' := c') (fun j hj => (same j (by omega)).1) (by omega)
    have sb : downBlocks f c = downBlocks (f-1) c + (2 * cap f - c f) := by
      unfold downBlocks
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    refine ⟨t, c'', st'', cur'', q'', B₁ + B₂, O₁ + O₂, ex1.trans ex2, seg₁.bind (fun v e => e ▸ seg₂), ?_, ?_,
      ht, fin⟩
    · rw [sb, ← bc]; omega
    · rw [sp, ← pc]; omega

#print axioms JAt.down_writes
end

section
variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Snap.toFive_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (h : Snap b r M 823 c st cur q s) (jo : JoinsOk r c st cur)
    (free : ¬ Written r 0xb2000) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (path : BootEvents r s) :
    LiveSegment im hash (fun t => Five b r M t ∧ BootEvents r t) s (tipBlocks 823 c + downBlocks 411 c)
      (tipPrice 823 c + downPrice r 411 c st cur) := by
  refine Snap.tips_writes seek tips twins batch hash (fun t => Five b r M t ∧ BootEvents r t) (downBlocks 411 c)
    (downPrice r 411 c st cur) c ?_ 823 c q s h (fun _ _ => rfl) (fun j a b' => by omega)
    path
  intro c' q' u hu hc hfull pw
  have grow : ∀ j, j < 824 → c j ≤ c' j := fun j hj => by
    by_cases lo : j < 412
    · rw [hc j lo]
    · rw [hfull j (by omega) hj]
      by_cases two : 2 ≤ j
      · exact h.heap.bound j two hj
      · omega
  have ja := hu.toJAt hfull free rootReg ports (jo.grow grow)
  obtain ⟨t, c'', st'', cur'', q'', B, O, ext, seg, hB, hO, jt, fin⟩ :=
    JAt.down_writes seek tips twins comb hloc hash 406 411 c' st cur q' u rfl ja
  rw [downPrice_low (fun j hj => hc j (by omega)) (by omega)] at hO
  rw [downBlocks_congr (fun j hj => hc j (by omega)) (by omega)] at hB
  exact (seg.bind (b' := 0) (o' := 0) (fun v e => .next (e ▸ ⟨⟨c'', st'', cur'', q'', jt, fin⟩, ext _ pw⟩))).weaken
    (by omega) (by omega)

#print axioms Snap.toFive_writes
end

section
variable {im : Image} {b rb ra : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur cur' : Nat → Word} {p : Point}

def EarlyOffer (r t : MachineState) (ra : Word) : Prop :=
  ∃ v, TopCall.Returned v t ra 1 (TopCall.pair v) ∧ v.getReg .x2 = r.getReg .x2 ∧
    Records v ∧ InList v 2 (v.getReg .x17) ∧ InList v 3 (v.getReg .x18)

def LiveWalkEnd (b : Word) (r : MachineState) (M : Nat → Nat) (ra : Word)
    (t : MachineState) : Prop := Five b r M t ∨ EarlyOffer r t ra

theorem start_end_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) (free : ¬ Written r 0xb2000)
    {v : MachineState} {cur₀ : Nat → Word} (sv : Start b r M c st cur₀ v)
    (ag₀ : ∀ j, 2 ≤ j → cur₀ j = cur j) (path : BootEvents r v) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents r t) v (joinBlocks + beta c)
      (mu r p c st cur + walkStatic) := by
  obtain ⟨cur₁, snap, jo, ag⟩ := Snap.of_start sv rootReg ports outs above free
  have seg := Snap.toFive_writes seek tips twins batch comb hloc hash snap jo free rootReg ports path
  have hb := blocks_le (c := c)
  have ho := price_le (r := r) (st := st) (p := p) (c := c)
    (fun j hj => (ag j hj).trans (ag₀ j hj))
  exact (seg.bind (b' := 0) (o' := 0) (fun u hu => .next ⟨.inl hu.1, hu.2⟩)).weaken
    ((Nat.add_zero _).le.trans hb) ((Nat.add_zero _).le.trans ho)

#print axioms start_end_writes
end

section
variable {im : Image} {b rb ra : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur cur' : Nat → Word} {p : Point}

theorem walk_all_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j)
    (inv : Inv b r M p s c st cur) (path : BootEvents r s) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents r t) s (beta c + joinBlocks) (walkSlack + mu r p c st cur) := by
  refine Inv.run_cont_writes seek tips twins hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents r t) walkSlack joinBlocks ?_ _ p s c st cur
    le_rfl inv path
  intro t e bb hx pw
  obtain ⟨p, s', c, st, cur, n, inv, hbb, hmu, cases⟩ := hx
  rw [hbb]
  have ws : walkSlack = walkStatic + 28763 := rfl
  rcases cases with ⟨k, hp, _, _, keep, tpc, _, hn⟩ | ⟨k, i, hp, root, keep, tpc, at43, hi, _, hn⟩
  · rw [hp] at inv hmu
    obtain ⟨v, ex1, run, sv⟩ := start_of_full_writes batch x28 inv keep tpc
    have tail := start_end_writes seek tips twins batch comb hloc hash rootReg ports outs above free
      (ra := ra) (p := .seek k) sv (fun _ _ => rfl) (ex1 _ pw)
    exact (LiveSegment.steps run tail).weaken (by omega) (by omega)
  · rw [hp] at inv hmu
    have rcv := inv.received k rfl
    have oth : c (otherChild 1 (st 1)) = owed (st 1) := by
      have := rcv.other; rw [root] at this; exact this
    have o2 : 2 ≤ otherChild 1 (st 1) := by unfold otherChild; omega
    have o3 : otherChild 1 (st 1) < 824 := by unfold otherChild; omega
    have bd := inv.heap.bound _ o2 o3
    have cs := cap_small (otherChild 1 (st 1))
    obtain ⟨v, ex1, run, ro⟩ := Exit.root_offer_writes seek tips hoff ctrl link free inv root keep tpc at43 hi
    by_cases flag : t.getReg .x26 = 0
    · obtain ⟨w, run2, rt⟩ := RootOffer.selected ret ro flag
      exact (LiveSegment.steps run (LiveSegment.steps run2 (.next ⟨.inr ⟨v, rt, ro.regs .x2 (by decide),
        ro.records, ro.left, ro.right⟩, (ex1 _ pw).read rt.mem⟩))).weaken
        (by omega) (by omega)
    · obtain ⟨w, ex2, run2, sv⟩ := start_of_restart_writes batch ret hres x28 inv.shape ro flag
      have tail := start_end_writes seek tips twins batch comb hloc hash rootReg ports outs above free
        (ra := ra) (p := .resume k) sv (fun _ _ => rfl) (ex2 _ (ex1 _ pw))
      exact (LiveSegment.steps run (LiveSegment.steps run2 tail)).weaken (by omega)
        (by omega)

#print axioms walk_all_writes
end

section
variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}

theorem walk_from_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    LiveSegment im hash (fun t => LiveWalkEnd b r M ra t ∧ BootEvents r t) r 99730 975912094 := by
  have inv := Inv.start shape hc hst heap pc x4 x6 x7 ports
  have hb := beta_le c₀
  have hm := mu_le inv
  have w := walk_all_writes seek tips twins batch comb hloc ret hoff hres hash x28 ctrl link free x6 ports
    outs above inv .start
  rw [joinBlocks_eq, walkSlack_eq] at w
  exact w.weaken (by omega) (by omega)

#print axioms walk_from_writes
end

section
variable {im : Image} {b rb ra : Word} {r q s : MachineState} {M : Nat → Nat}
  {c st : Nat → Nat} {cur : Nat → Word} {f : Nat}

/-- Uniform price of the lazy part, including the last dispatch. -/
def lazyPrice (f : Nat) : Nat :=
  recSum (cap f) + stepSum (stepCap f) + 220 * stepCap f + 25

theorem JAt.lazyPrice_bound (h : JAt b r M b f c st cur q s) :
    jPot r f c st cur + 25 ≤ lazyPrice f := by
  have hx := h.stepOk f h.lo le_rfl
  have hj : joinCost r f (st f) (cur f) ≤ stepSum (stepCap f) + 220 * stepCap f := by
    by_cases lt : st f < stepCap f
    · have e := joinCost_le (r := r) (j := f) lt (cur f)
      unfold stepLeft at e
      omega
    · have eq : st f = stepCap f := by omega
      have z : cur f = 0 := by
        by_contra nz
        exact lt (h.curOk f h.lo le_rfl nz).1
      simp [joinCost, z, eq, stepLeft]
  unfold jPot recLeft lazyPrice
  omega

/-- The right child at the last join, together with the saved root fields. -/
theorem JAt.last_context (h : JAt b r M (TopSeek.loc b 159) 2 c st cur q s)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra)
    {g : HT3.Loop.Layout} (gf : g.f = (frame 2).toNat) (ga : g.a = listStart q 2)
    (gd : g.d = outStart q 2) (gc : g.cap = cap 2) :
    ∃ n, n ≤ 7183 ∧ HT3.Last.Context s g ra (outStart q 3) n := by
  obtain ⟨ys, len, used, data, slots⟩ := (h.mem.done 3 (by decide) (by decide)).out
  have al := h.shape.listAlign 3 (by decide) (by decide)
  have top := h.top 3 (by decide) (by decide)
  have left : TopSeek.word s (frame 1) 16 = frame 2 := by
    rw [word_lo s _ 16 rfl rfl, lo32,
      h.heap.static h.shape (by decide : 1 ≤ 1) (by decide) 16 (by decide) (by decide)
        (by decide) (by decide)]
    have e := h.shape.left 1 le_rfl (by decide)
    rw [lo32, if_pos (by decide)] at e
    exact e
  have saved : TopCall.Saved s ra :=
    ⟨(h.regs .x3 (by decide)).trans ctrl, (h.heap.outside _ h.free).trans (h.link.trans link)⟩
  have out := h.mem.outW 3 (by decide) (by decide)
  refine ⟨ys.length, len.trans (cap_small _), gf, ?_, h.x6, saved, ?_, out, used, ?_, ?_⟩
  · rw [ga]; exact h.above 2 le_rfl (by decide)
  · change TopBatch.read s ((frame 1).toNat + 16) = (frame 2).toNat
    rw [read_frame s (by decide) 16 (by decide), left]
  · have sep := h.apart 2 3 le_rfl (by decide) (by decide)
    rw [gd, gc]
    unfold outStart
    omega
  · refine ⟨by unfold outStart; omega, by unfold outStart; omega, ?_⟩
    intro i hi
    obtain ⟨j, hj, eq⟩ := slots _ (Output.get data hi)
    change TopBatch.read s (outStart q 3 + 4*i) % 8 = 0 ∧
      TopBatch.read s (outStart q 3 + 4*i) + 32 ≤ 2^24
    rw [eq]
    constructor <;> omega

theorem JAt.last_batch_writes (code : HT3.Matched.Blocks im rb)
    (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M (TopSeek.loc b 159) 2 c st cur q s)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra) (hash : Hash) :
    ∃ t B O, ExtendsWrites s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ cap 2 ∧
      O ≤ combinePrice 2 ∧ t.getReg .x2 = r.getReg .x2 ∧ ∃ m n, m ≤ 7183 ∧ n ≤ 7183 ∧ HT3.Last.Ready t rb ra m n ∧ RootRows t m n := by
  obtain ⟨g, gf, ga, gr, gd, gc, kids, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := h.pc.trans hloc
  obtain ⟨t, ys, cc, o, bt, _, cyc, seg⟩ := HT3.FixedBatch.batchLive code pc inp hash
  obtain ⟨n, hn, ctx⟩ := h.last_context ctrl link gf ga gd gc
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound 2 le_rfl le_rfl (by decide)
  have sib := cap_sibling (j := 2) (by decide)
  have ext : ExtendsWrites s t := fun _ path =>
    path.batch (j := 2) le_rfl (by decide) gf (kids.trans (frame_nat (by decide))) gc
      (gr.le.trans bnd) code pc inp bt
  refine ⟨t, cc.blocks, o, ext, seg, by omega, ?_,
    (bt.regs .x2 (by decide)).trans (h.regs .x2 (by decide)), _, n,
    (survivors_le ys).trans (hy.trans (gc.le.trans (cap_small 2))), hn,
    HT3.Last.ready inp ctx bt, lastRows inp ctx bt⟩
  have s1 : HT3.Loop.setup g ≤ 11 := by unfold HT3.Loop.setup; split_ifs <;> omega
  have s2 : HT3.Loop.comparisons g ≤ (cap (2*2) + 1) * cap (2*2) := by
    unfold HT3.Loop.comparisons
    exact Nat.mul_le_mul (by omega) (by omega)
  have s3 : (7 * g.r + 16) * ys.length ≤ (7 * cap 2 + 16) * cap 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  have s4 : (7 * (g.r + g.cap) + 47) * cc.blocks ≤ (14 * cap 2 + 47) * cap 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold combinePrice
  omega

def AtScanOrReturned (rb ra : Word) (r t : MachineState) : Prop :=
  BootEvents r t ∧
    ((t.getReg .x2 = r.getReg .x2 ∧ ∃ m n : Nat, m ≤ 7183 ∧ n ≤ 7183 ∧
      HT3.Last.Ready t rb ra m n ∧ RootRows t m n) ∨ EarlyOffer r t ra)

#print axioms JAt.lazyPrice_bound
#print axioms JAt.last_context
#print axioms JAt.last_batch_writes

theorem five_prices :
    cap 5 + 2 * cap 4 + 2 * cap 3 + cap 2 + cap 2 = 33208 ∧
    combinePrice 5 + (lazyPrice 4 + combinePrice 4) +
      (lazyPrice 3 + combinePrice 3) + lazyPrice 2 + combinePrice 2 = 2698913883 := by
  decide +kernel

theorem Five.to_scan_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ctrl : r.getReg .x3 = 0xb2000) (link : r.getMem 0xb2000 = ra)
    (hash : Hash) (cut : Five b r M s) (path : BootEvents r s) :
    LiveSegment im hash (AtScanOrReturned rb ra r) s 33208 2698913883 := by
  obtain ⟨c5, st5, cur5, q5, h5, _⟩ := cut
  obtain ⟨s4, B5, O5, ex5, seg5, hb5, ho5, h4⟩ :=
    h5.combine_writes comb hloc (by decide) hash
  obtain ⟨s3, c3, st3, cur3, q3, B4, O4, ex4, seg4, hb4, ho4, h3, _⟩ :=
    h4.frame_writes seek tips twins comb hloc (by decide) hash
  obtain ⟨s2, c2, st2, cur2, q2, B3, O3, ex3, seg3, hb3, ho3, h2, _⟩ :=
    h3.frame_writes seek tips twins comb hloc (by decide) hash
  change JAt b r M b 2 c2 st2 cur2 q2 s2 at h2
  obtain ⟨u, c', st', cur', L, U, exl, segl, hl, hu, at2, _, _⟩ :=
    JAt.lazy_writes seek tips twins hash _ c2 st2 cur2 s2 rfl h2
  obtain ⟨t, B2, O2, ex2, seg2, hb2, ho2, ready⟩ :=
    at2.last_batch_writes comb hloc ctrl link hash
  have endPath := ex2 r (exl r (ex3 r (ex4 r (ex5 r path))))
  have post : AtScanOrReturned rb ra r t := ⟨endPath, .inl ready⟩
  have sa := seg5.bind (final := Eq s3) (b' := B4) (o' := O4) (fun _ e => e ▸ seg4)
  have sb := sa.bind (final := Eq s2) (b' := B3) (o' := O3) (fun _ e => e ▸ seg3)
  have sc := sb.bind (final := Eq u) (b' := L) (o' := U) (fun _ e => e ▸ segl)
  have sd := sc.bind (final := Eq t) (b' := B2) (o' := O2) (fun _ e => e ▸ seg2)
  have hb := at2.heap.bound 2 le_rfl le_rfl (by decide)
  have hp4 : jPot r 4 c5 st5 cur5 + 25 ≤ lazyPrice 4 := h4.lazyPrice_bound
  have hp3 : jPot r 3 c3 st3 cur3 + 25 ≤ lazyPrice 3 := h3.lazyPrice_bound
  have hp2 := h2.lazyPrice_bound
  change B4 + c5 4 ≤ 2 * cap 4 at hb4
  change B3 + c3 3 ≤ 2 * cap 3 at hb3
  change O4 ≤ jPot r 4 c5 st5 cur5 + 25 + combinePrice 4 at ho4
  change O3 ≤ jPot r 3 c3 st3 cur3 + 25 + combinePrice 3 at ho3
  obtain ⟨blocks, ordinary⟩ := five_prices
  exact (sd.bind (final := AtScanOrReturned rb ra r) (b' := 0) (o' := 0)
    (fun _ e => .next (e ▸ post))).weaken (by omega) (by omega)

#print axioms five_prices
#print axioms Five.to_scan_writes
end

section
variable {im : Image} {b rb ra : Word} {r : MachineState} {M : Nat → Nat} {c₀ st₀ : Nat → Nat}

theorem walk_to_scan_writes (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (shape : Shape r M) (hc : ∀ j, c₀ j = if j = 512 then 1 else 0)
    (hst : ∀ j, st₀ j = if j = 256 then 1 else 0) (heap : Heap r r c₀ st₀ (fun _ => 0))
    (pc : r.pc = b) (x4 : r.getReg .x4 = frame 256) (x6 : r.getReg .x6 = frame 1)
    (x7 : r.getReg .x7 = 0) (ports : TopHash.Ports r)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) :
    LiveSegment im hash (AtScanOrReturned rb ra r) r 132938 3674825977 := by
  have pre := walk_from_writes seek tips twins batch comb hloc ret hoff hres hash
    shape hc hst heap pc x4 x6 x7 ports x28 ctrl link free outs above
  refine pre.bind (b' := 33208) (o' := 2698913883) ?_
  rintro t ⟨stop, path⟩
  rcases stop with cut | early
  · exact cut.to_scan_writes seek tips twins comb hloc ctrl link hash path
  · exact (LiveSegment.next (post := AtScanOrReturned rb ra r)
      (s := t) ⟨path, .inr early⟩).weaken (by decide) (by decide)

#print axioms walk_to_scan_writes
end

section
open HT3.Launch (Loaded)
open HT3.Launch.Layout (walkStart walkCapacity walkHeap walkRegisters walkShape
  initialCount initialStep start roundtrip)
open HT3.Frames (addr capacity)
variable {im : Image} {r : MachineState} {seed : BitVec 128} {ra sp : Word} {h : Hash}

theorem loaded_used (a : Loaded .sign h seed ra sp r) {j : Nat} (lo : 2 ≤ j) (hi : j < 824) :
    TopBatch.read r (node j + 52) = start j + 64 * capacity j := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback j (by omega) hi
  have bounds := (allocation hi).2
  have base := HT3.Frames.addr_nat (j := j) (by omega)
  have nat : (addr j + 48).toNat = 0x92000 + 64*j + 48 := by
    rw [BitVec.toNat_add_of_lt (by omega),base] <;> rfl
  have ne : addr j + 48 ≠ addr 512 := by
    intro bad
    rw [bad,HT3.Frames.addr_nat (by decide)] at nat
    omega
  have ne' : addr j + 48 ≠ addr 256 + 24 := by
    intro bad
    rw [bad,show (addr 256 + 24).toNat = 0x96018 from rfl] at nat
    omega
  have same := (par.keep _ ne ne').trans (mem _ (by omega) (by omega))
  have eq : TopSeek.word r (addr j) 52 = TopSeek.word v (addr j) 52 := by
    rw [TopSeek.word, TopSeek.word, show alignToDword (BitVec.ofNat 64 52) = 48 from rfl, same]
  rw [readAt r hi, eq, TopSeek.word_eq_getWord32 (by omega)]
  rw (config := { transparency := .default }) [fields.used,outputWord,roundtrip (by omega)]
  rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem loaded_outs (a : Loaded .sign h seed ra sp r) : Outs r := by
  have pool := (walkHeap a).pool a
  constructor
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo]
    exact (pool j lo hi).2.1
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo]
    exact loaded_used a lo hi
  · intro j lo hi
    rw [show (frame j).toNat = node j from frame_nat (by omega), outStart,
      walkStart a (by omega) hi, walkCapacity lo, (pool j lo hi).2.2]
    omega
  · intro j k lo lt hi
    have e := HT3.Launch.Layout.mono (show j+1 ≤ k from lt)
    rw [start] at e
    rw [walkStart a (by omega) (by omega : j < 824), walkStart a (by omega) hi, walkCapacity lo]
    exact e
  · intro j lo hi
    rw [walkStart a (by omega) hi, walkCapacity lo]
    exact (allocation hi).2.trans (by decide)

theorem loaded_free (a : Loaded .sign h seed ra sp r) : ¬ Written r 0xb2000 := by
  rintro (port | ⟨j, _, hi, eq | eq⟩ | ⟨j, lo, hi, bounds⟩)
  · exact (by unfold portArea; decide : ¬ portArea 0xb2000) port
  · have e := congrArg BitVec.toNat eq
    rw [frame_nat (by omega)] at e
    change 0xb2000 = _ at e
    omega
  · have e := congrArg BitVec.toNat eq
    change (0xb2000 : Word).toNat = (frame j + BitVec.ofNat 64 24).toNat at e
    rw [frame_add_nat hi 24 (by decide)] at e
    change 0xb2000 = _ at e
    omega
  · have low := bounds.1
    rw [walkStart a (by omega) hi] at low
    exact (by decide : ¬ 0xc0000 ≤ (0xb2000 : Word).toNat) ((allocation hi).1.trans low)

theorem walk_loaded_writes (seek : CodeAt im 0x5a3c TopSeek.code)
    (tips : CodeAt im (TopSeek.loc 0x5a3c 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc 0x5a3c 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc 0x5a3c 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im 0x5808) (ret : TopCall.Code im 0x5808)
    (a : Loaded .sign h seed ra sp r) :
    LiveSegment im h (AtScanOrReturned 0x5808 ra r) r 132938 3674825977 := by
  obtain ⟨x4, x6, x7, ports, _, _⟩ := walkRegisters a
  refine walk_to_scan_writes (c₀ := initialCount) (st₀ := initialStep)
    seek tips twins batch comb (by decide) ret (by decide) (by decide) h
    (walkShape a) (fun _ => rfl) (fun _ => rfl) (walkHeap a) a.pc x4 x6 x7 ports
    a.last a.initial.1.control.link.ctrl a.link (loaded_free a) (loaded_outs a) ?_
  intro j lo hi
  rw [walkStart a (by omega) hi]
  exact (allocation hi).1

#print axioms loaded_used
#print axioms loaded_outs
#print axioms loaded_free
#print axioms walk_loaded_writes
end

end Alias29.U2752.SignerLog.HT3Walk
