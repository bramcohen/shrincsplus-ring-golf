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

def ExtendsWrites (hash : Hash) (s t : MachineState) : Prop :=
  ∀ a, BootEvents hash a s → BootEvents hash a t

theorem ExtendsWrites.trans {hash : Hash} {s t u : MachineState}
    (x : ExtendsWrites hash s t) (y : ExtendsWrites hash t u) : ExtendsWrites hash s u :=
  fun a p => y a (x a p)

#print axioms ExtendsWrites.trans

section
variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem Inv.descend_writes {hash : Hash} (inv : Inv b r M (.seek k) s c st cur) (code : CodeAt im b TopSeek.code)
    (lo : 1 ≤ k) (hk : k < 412) (dem : cur k = 0) (room : 2 ≤ k → c k < cap k) :
    ∃ t n, ExtendsWrites hash s t ∧ Steps im s n n t ∧ n ≤ 18 ∧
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
    ∃ v o, ExtendsWrites hash s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧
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
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, input, modulus, saved⟩ :=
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
  have ext : ExtendsWrites hash s v := by
    intro a path
    refine path.put ptr (by omega) hk room ?_ store (.tip lo saved)
      (.tip lo fit modulus (by rw [input] at saved; exact saved))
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
    ∃ v o, ExtendsWrites hash s v ∧ LiveSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧ v.pc = b ∧
      v.getReg .x4 = frame k ∧ Heap r v (Function.update c k (c k + 1)) st cur ∧ Records v ∧
      (∀ i, i ∉ storeScratch → v.getReg i = s.getReg i) ∧
      (∀ q, q ≠ frame k → ¬ portArea q → ¬ listArea r k q → v.getMem q = s.getMem q) := by
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    heap.tip_inputs shape ports ptr lo hk room
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, input, modulus, saved⟩ :=
    tip_event_any seek tips twins pc nr span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := heap.after_store shape ptr (by omega) hk room store
  have memKeep := store_mem heap shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  have ext : ExtendsWrites hash s v := by
    intro a path
    refine path.put ptr (by omega) hk room ?_ store (.tip lo saved)
      (.tip lo fit modulus (by rw [input] at saved; exact saved))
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

theorem Inv.advance_writes {hash : Hash} {p : Point} (inv : Inv b r M p s c st cur) (code : CodeAt im b TopSeek.code)
    {u : MachineState} (lo : 1 ≤ j) (hj : j < 412) (pc : u.pc = loc b 51)
    (keep : Kept s u) (x4 : u.getReg .x4 = frame j) (x13 : u.getReg .x13 = BitVec.ofNat 64 (st j))
    (small : st j + 1 < 2^32) :
    ∃ t, ExtendsWrites hash s t ∧ Steps im u 4 4 t ∧ t.pc = b ∧ t.getReg .x4 = frame j ∧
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

theorem Inv.resume_exhaust_writes {hash : Hash} (inv : Inv b r M (.resume k) s c st cur)
    (code : CodeAt im b TopSeek.code) {u : MachineState} {n : Nat}
    (t0 : MachineState) (run0 : Steps im s 6 6 t0) (keep0 : Kept s t0)
    (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (at24 : AtRange r t0 (k/2) (st (k/2)) 0) (hn : n = 11 + 4 * owed (st (k/2))) :
    ∃ v o, ExtendsWrites hash s v ∧ Steps im s o o v ∧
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
    inv.advance_writes (hash := hash) code (j := k/2) (by omega) (by omega) pc kp (by rw [x4, at24.ptr])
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

theorem Inv.live_exhaust_writes {hash : Hash} (inv : Inv b r M (.seek j) s c st cur)
    (code : CodeAt im b TopSeek.code) (lo : 2 ≤ j) (hj : j < 412) (live : cur j ≠ 0)
    {t0 : MachineState} (run0 : Steps im s 15 15 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 j (st j) (pos r j (st j) (cur j)))
    {n : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (hn : n = 11 + 4 * (owed (st j) - pos r j (st j) (cur j))) :
    ∃ v o, ExtendsWrites hash s v ∧ Steps im s o o v ∧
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
    inv.advance_writes (hash := hash) code (j := j) (by omega) hj pc kp (by rw [x4, at24.ptr])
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

end Alias29.U2752.SignerLog.HT3Walk
