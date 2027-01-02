import SignLogBootTips2752

/-! Lazy joins and full batches down to frame five.
See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

section
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {pcv pcv' : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.full_writes {hash : Hash} (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (isFull : c f = cap f) :
    ∃ t, ExtendsWrites hash s t ∧ Steps im s 4 4 t ∧ JAt b r M (loc b 159) f c st cur q t := by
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

theorem JAt.fresh_writes {hash : Hash} (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (room : c f < cap f) (fresh : cur f = 0) :
    (c (2*f) + c (2*f+1) ≤ st f ∧ ∃ t, ExtendsWrites hash s t ∧ Steps im s 25 25 t ∧ JAt b r M (loc b 159) f c st cur q t) ∨
    (st f < c (2*f) + c (2*f+1) ∧ ∃ u, Steps im s 26 26 u ∧ u.pc = loc b 24 ∧ Kept s u ∧
      AtRange q u f (st f) 0) := by
  have fw := h.words
  have lo := h.lo; have hf := h.hi
  have space : (word s (HT3Walk.frame f) 4).ult (word s (HT3Walk.frame f) 8) = true := by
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

theorem JAt.advance_writes {hash : Hash} (code : CodeAt im b TopSeek.code) (h : JAt b r M b f c st cur q s)
    (pc : u.pc = loc b 51) (keep : Kept s u) (x4 : u.getReg .x4 = HT3Walk.frame f)
    (x13 : u.getReg .x13 = BitVec.ofNat 64 (st f)) (lt : st f < stepCap f) :
    ∃ t, ExtendsWrites hash s t ∧ Steps im u 4 4 t ∧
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
    (∃ t n, ExtendsWrites hash s t ∧ Steps im u n n t ∧
        n ≤ 25 + 4 * (min (owed (st f)) (c (otherChild f (st f))) - p₀) ∧
        JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t) ∨
    (∃ v i kk n, ExtendsWrites hash s v ∧ p₀ + i < min (owed (st f)) (c (otherChild f (st f))) ∧ n ≤ 15 + 4 * (i + 1) ∧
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
    obtain ⟨w, ext, run2, hw⟩ := h.advance_writes (hash := hash) code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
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
    rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16, same, _⟩
    · obtain ⟨w, ext, run2, hw⟩ := h.advance_writes (hash := hash) code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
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
        match_one_writes code tips twins ht.shape ht.heap ht.mem ht.top ht.portsS ht.x6 ht.mode tpc
          (agreeAt_of_scan keepT x20 x16 same) at43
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
  ∃ t c' st' cur' B O, ExtendsWrites hash s t ∧ LiveSegment im hash (Eq t) s B O ∧ B + c f ≤ c' f ∧
    O + jPot r f c' st' cur' ≤ jPot r f c st cur + 25 ∧
    JAt b r M (loc b 159) f c' st' cur' q t ∧
    (∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) ∧
    (c' f = cap f ∨ (cur' f = 0 ∧ c (2*f) + c (2*f+1) ≤ st' f))
end

section
open TopSeek (loc Span Kept)
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

theorem LazyWrites.cons {hash : Hash} {c st c₁ st₁ : Nat → Nat} {cur cur₁ : Nat → Word} {u : MachineState}
    {B₀ O₀ : Nat} (ext : ExtendsWrites hash s u) (seg : LiveSegment im hash (Eq u) s B₀ O₀) (hb : B₀ + c f ≤ c₁ f)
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
    (ext : ExtendsWrites hash s t) (run : Steps im s n n t) (hn : n ≤ 25) (ht : JAt b r M (loc b 159) f c st cur q t)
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
  · obtain ⟨t, ext, run, ht⟩ := h.full_writes (hash := hash) code full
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
  · rcases h.fresh_writes (hash := hash) code room fresh with ⟨dn, t, ext, run, ht⟩ | ⟨nd, u, run, upc, keep, at24⟩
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
    ∃ t B O, ExtendsWrites hash s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ cap f ∧ O ≤ combinePrice f ∧
      JAt b r M b (f-1) c st cur t t := by
  have hf := h.hi
  obtain ⟨g, gf, ga, gr, gd, gc, kids, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := by rw [h.pc, hloc]
  obtain ⟨t, ys, cc, o, ⟨bt,actual⟩, _, cyc, seg⟩ := HT3.FixedBatch.batchLive code pc inp hash
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have sib := cap_sibling hf
  have seekEq : TopBatch.seek (TopCombine.loc rb 300) = b := by rw [← hloc, seek_loc]
  have ext : ExtendsWrites hash s t := by
    intro a path
    exact path.batch (j := f) h.lo hf (gf.trans (frame_nat (by omega)))
      (kids.trans (frame_nat (by omega))) gc (gr.le.trans bnd) code pc inp bt actual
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
    ∃ t c' st' cur' q' B O, ExtendsWrites hash s t ∧ LiveSegment im hash (Eq t) s B O ∧ B + c f ≤ 2 * cap f ∧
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
      ∃ t c' st' cur' q' B O, ExtendsWrites hash s t ∧ LiveSegment im hash (Eq t) s B O ∧ B ≤ downBlocks f c ∧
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
    (free : ¬ Written r 0xb2000) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (path : BootEvents hash r s) :
    LiveSegment im hash (fun t => Five b r M t ∧ BootEvents hash r t) s (tipBlocks 823 c + downBlocks 411 c)
      (tipPrice 823 c + downPrice r 411 c st cur) := by
  refine Snap.tips_writes seek tips twins batch hash (fun t => Five b r M t ∧ BootEvents hash r t) (downBlocks 411 c)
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

end Alias29.U2752.SignerLog.HT3Walk
