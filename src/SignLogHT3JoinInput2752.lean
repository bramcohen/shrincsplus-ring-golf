import SignLogHT3JoinPaths2752
import SignLogHT3WalkExhaust2752
import HT3LoopInput2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc Span Kept)
variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.range (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (h : JAt b r M b f c st cur q s) (keep : Kept s u) (pc : u.pc = loc b 24)
    {p₀ : Nat} (at24 : AtRange q u f (st f) p₀) (lt : st f < stepCap f)
    (hp : p₀ ≤ owed (st f)) (hc : p₀ ≤ c (otherChild f (st f))) (room : c f < cap f)
    (hash : Hash) :
    (∃ t n, Steps im u n n t ∧
        n ≤ 25 + 4 * (min (owed (st f)) (c (otherChild f (st f))) - p₀) ∧
        JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t) ∨
    (∃ v i kk n, p₀ + i < min (owed (st f)) (c (otherChild f (st f))) ∧ n ≤ 15 + 4 * (i + 1) ∧
        FixedSegment im hash (Eq v) u 1 (n + (5 + (60 + kk))) ∧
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
  ·
    obtain ⟨t, run, tpc, keepT, x4, x13⟩ := draw_long code pc mode pS dS lg
    obtain ⟨w, run2, hw⟩ := h.advance code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) lt
    exact .inl ⟨w, 11 + 4, run.trans run2, by omega, hw⟩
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
    · obtain ⟨w, run2, hw⟩ := h.advance code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
        (by rw [x13, at24.step]) lt
      exact .inl ⟨w, _, run.trans run2, by omega, hw⟩
    · have ht := hu.kept_move keepT tpc (x4.trans at24.ptr)
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      have hmo := Nat.min_le_left (owed x) (c (otherChild f x))
      have hmc := Nat.min_le_right (owed x) (c (otherChild f x))
      have at43 : MatchAt q t f x (p₀ + i + 1) :=
        ⟨x4.trans at24.ptr, by rw [x14]; exact at24.side,
          by rw [x16, slotN (i+1) (by omega)]; ring, by rw [x20, curN]⟩
      obtain ⟨v, kk, seg, hkk, vpc, vptr, vregs, vheap, vkeep⟩ :=
        match_one code tips twins ht.shape ht.heap ht.mem ht.top ht.portsS ht.x6 ht.mode tpc at43
          lo hf room hd (by omega) (by omega) hash
      have x16N : (t.getReg .x16).toNat = listStart q (otherChild f x) + 32 * (p₀ + i + 1) :=
        at43.cursor
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      refine .inr ⟨v, i, kk, _, hmi, by omega, FixedSegment.steps run seg, hkk, t.getReg .x16,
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc)
variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

def jPot (r : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  recLeft (cap f) (c f) + joinCost r f (st f) (cur f)

def LazyOut (im : Image) (hash : Hash) (b : Word) (r : MachineState) (M : Nat → Nat) (f : Nat)
    (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState) : Prop :=
  ∃ t c' st' cur' B O, FixedSegment im hash (Eq t) s B O ∧ B + c f ≤ c' f ∧
    O + jPot r f c' st' cur' ≤ jPot r f c st cur + 25 ∧
    JAt b r M (loc b 159) f c' st' cur' q t ∧
    (∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) ∧
    (c' f = cap f ∨ (cur' f = 0 ∧ c (2*f) + c (2*f+1) ≤ st' f))

theorem LazyOut.cons {hash : Hash} {c st c₁ st₁ : Nat → Nat} {cur cur₁ : Nat → Word} {u : MachineState}
    {B₀ O₀ : Nat} (seg : FixedSegment im hash (Eq u) s B₀ O₀) (hb : B₀ + c f ≤ c₁ f)
    (ho : O₀ + jPot r f c₁ st₁ cur₁ ≤ jPot r f c st cur)
    (same : ∀ j, j ≠ f → c₁ j = c j ∧ st₁ j = st j ∧ cur₁ j = cur j)
    (tail : LazyOut im hash b r M f c₁ st₁ cur₁ q u) : LazyOut im hash b r M f c st cur q s := by
  obtain ⟨t, c', st', cur', B, O, seg2, hb2, ho2, ht, same2, fin⟩ := tail
  have := ht.lo
  have k1 := same (2*f) (by omega)
  have k2 := same (2*f+1) (by omega)
  refine ⟨t, c', st', cur', B₀ + B, O₀ + O, seg.bind (fun v e => e ▸ seg2), by omega, by omega, ht,
    fun j hj => ⟨(same2 j hj).1.trans (same j hj).1, (same2 j hj).2.1.trans (same j hj).2.1,
      (same2 j hj).2.2.trans (same j hj).2.2⟩, ?_⟩
  rcases fin with e | ⟨e1, e2⟩
  · exact .inl e
  · exact .inr ⟨e1, by rw [← k1.1, ← k2.1]; exact e2⟩

theorem LazyOut.stop {hash : Hash} {c st : Nat → Nat} {cur : Nat → Word} {t : MachineState} {n : Nat}
    (run : Steps im s n n t) (hn : n ≤ 25) (ht : JAt b r M (loc b 159) f c st cur q t)
    (fin : c f = cap f ∨ (cur f = 0 ∧ c (2*f) + c (2*f+1) ≤ st f)) :
    LazyOut im hash b r M f c st cur q s :=
  ⟨t, c, st, cur, 0, n, FixedSegment.steps run (.next rfl), by omega, by omega, ht,
    fun _ _ => ⟨rfl, rfl, rfl⟩, fin⟩

theorem recLeft_step {N c : Nat} (h : c < N) : recLeft N c = recLeft N (c+1) + recCost c := by
  unfold recLeft; rw [recSum_succ]; have := recSum_mono (Nat.succ_le_of_lt h)
  rw [recSum_succ] at this; omega

theorem owed_le (x : Nat) : owed x ≤ x / 2 + 1 := by unfold owed; omega

theorem JAt.lazy (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash) :
    ∀ n (c st : Nat → Nat) (cur : Nat → Word) (s : MachineState), jPot r f c st cur = n →
      JAt b r M b f c st cur q s → LazyOut im hash b r M f c st cur q s := by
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
  · obtain ⟨t, run, ht⟩ := h.full code full
    exact LazyOut.stop run (by omega) ht (.inl full)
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
  · rcases h.fresh code room fresh with ⟨dn, t, run, ht⟩ | ⟨nd, u, run, upc, keep, at24⟩
    · exact LazyOut.stop run (by omega) ht (.inr ⟨fresh, dn⟩)
    have lt : st f < stepCap f := by
      have := h.mem.bound (2*f) (by omega) (by omega)
      have := h.mem.bound (2*f+1) (by omega) (by omega)
      unfold stepCap; omega
    have jc : joinCost r f (st f) (cur f) = joinCost r f (st f) 0 := by rw [fresh]
    rcases h.range code tips twins keep upc at24 lt (Nat.zero_le _) (Nat.zero_le _) room hash with
      ⟨t, k, run2, hk, ht⟩ | ⟨v, i, kk, m, hi, hm, seg, hkk, y, yN, hv⟩
    ·
      have adv := joinCost_advance (r := r) hf lt
      unfold stepCost at adv
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 26 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self, jc]; omega
      exact LazyOut.cons (FixedSegment.steps (run.trans run2) (.next rfl)) (by omega)
        (by omega) (upd_same _ _ _ 0 0 (.inr rfl) (.inl rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl ht)
    ·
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
      refine LazyOut.cons (FixedSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)
  · obtain ⟨u, i, run, upc, keep, at24, i1, i2, i3, lt, hp⟩ := h.live code room fresh
    rcases h.range code tips twins keep upc at24 lt i2 i3 room hash with
      ⟨t, k, run2, hk, ht⟩ | ⟨v, i', kk, m, hi, hm, seg, hkk, y, yN, hv⟩
    · have lv := joinCost_live (r := r) lt fresh hp
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 15 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self]; omega
      exact LazyOut.cons (FixedSegment.steps (run.trans run2) (.next rfl)) (by omega)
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
      refine LazyOut.cons (FixedSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel
variable {b : Word} {r q s : MachineState} {M : Nat → Nat} {pcv : Word} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem Output.get {d : Nat} {ys : List Nat} (h : TopBatch.Output s d ys) {i : Nat}
    (hi : i < ys.length) : TopBatch.read s (d + 4 * i) ∈ ys := by
  induction ys generalizing d i with
  | nil => simp at hi
  | cons p rest ih =>
    obtain ⟨hd, tl⟩ := h
    rcases i with _ | i
    · simp [hd]
    · have := ih tl (i := i) (by simp at hi; omega)
      rw [show d + 4 * (i+1) = d + 4 + 4 * i by ring]
      exact List.mem_cons_of_mem _ this

theorem w_nat {n : Nat} (h : n < 2^64) : (TopBatch.w n).toNat = n := by
  unfold TopBatch.w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem child_facts (h : JAt b r M pcv f c st cur q s) {k : Nat} (fk : f < k) (hk : k < 824) :
    ∃ ys : List Nat, ys.length ≤ cap k ∧
      TopBatch.read s ((frame k).toNat + 48) = outStart q k ∧
      TopBatch.read s ((frame k).toNat + 52) = outStart q k + 4 * ys.length ∧
      ∀ i < ys.length, TopHash.Span (TopBatch.w (TopBatch.read s (outStart q k + 4 * i))) 32 := by
  have lo0 := h.lo
  obtain ⟨ys, len, used, data, slots⟩ := (h.mem.done k fk hk).out
  refine ⟨ys, len, h.mem.outW k (by omega) hk, used, fun i hi => ?_⟩
  obtain ⟨i', hi', e⟩ := slots _ (Output.get data hi)
  have lo := h.shape.listLo k (by omega) hk
  have al := h.shape.listAlign k (by omega) hk
  have tp := h.top k (by omega) hk
  rw [e]
  have wn : (TopBatch.w (listStart q k + 32 * i')).toNat = listStart q k + 32 * i' := w_nat (by omega)
  exact ⟨by rw [wn]; omega, by rw [wn]; unfold MEMORY_BYTES; omega, by rw [wn]; omega⟩

theorem divisor_nat {m : Nat} (h : Fits m) : (divisor m).toNat = m := by
  obtain ⟨_, hm, _⟩ := h
  unfold divisor; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem JAt.input (h : JAt b r M pcv f c st cur q s) :
    ∃ g : HT3.Loop.Layout, g.f = (frame f).toNat ∧ g.a = listStart q f ∧ g.r = c f ∧
      g.d = outStart q f ∧ g.cap = cap f ∧ g.kids = (frame (2*f)).toNat ∧
      g.m ≤ cap (2*f) ∧ g.n ≤ cap (2*f+1) ∧
      HT3.Loop.Input g (frame (f/2)).toNat (M (f/2)) s := by
  have lo := h.lo; have hf := h.hi
  have FN (j : Nat) (hj : j < 824) : (frame j).toNat = 0x92000 + 64*j := frame_nat (by omega)
  have f0 := FN f (by omega); have f1 := FN (2*f) (by omega); have f2 := FN (2*f+1) (by omega)
  have f3 := FN (f/2) (by omega)
  obtain ⟨ysL, lenL, outL, usedL, spanL⟩ := child_facts h (k := 2*f) (by omega) (by omega)
  obtain ⟨ysR, lenR, outR, usedR, spanR⟩ := child_facts h (k := 2*f+1) (by omega) (by omega)
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have la := h.shape.listAlign f (by omega) (by omega)
  have ll := h.shape.listLo f (by omega) (by omega)
  have l1 := h.shape.listAlign (2*f) (by omega) (by omega)
  have l2 := h.shape.listAlign (2*f+1) (by omega) (by omega)
  have ap1 := h.apart f (2*f) (by omega) (by omega) (by omega)
  have ap2 := h.apart (2*f) (2*f+1) (by omega) (by omega) (by omega)
  have t0 := h.top f (by omega) (by omega)
  have t1 := h.top (2*f) (by omega) (by omega)
  have t2 := h.top (2*f+1) (by omega) (by omega)
  have cp : 0 < cap f := by unfold cap; split_ifs <;> omega
  have fw := h.words
  have mod := h.shape.modulus (f/2) (by omega) (by omega)

  have par : TopBatch.read s ((frame f).toNat + 20) = (frame (f/2)).toNat := by
    have e : hi32 s (frame f + BitVec.ofNat 64 16) = frame (f/2) := by
      unfold hi32
      rw [h.heap.static h.shape (by omega) (by omega) 16 (by decide) (by decide) (by decide)
        (by decide)]
      have l := h.shape.parent f (by omega) (by omega)
      unfold hi32 at l; exact l
    rw [read_frame s (by omega) 20 (by decide), word_hi s _ 20 16 rfl rfl, e]
  have modR : TopBatch.read s ((frame (f/2)).toNat + 12) = M (f/2) := by
    have e : hi32 s (frame (f/2) + BitVec.ofNat 64 8) = divisor (M (f/2)) := by
      unfold hi32
      rw [h.heap.static h.shape (by omega) (by omega) 8 (by decide) (by decide) (by decide)
        (by decide)]
      have l := mod.2
      unfold hi32 at l; exact l
    rw [read_frame s (by omega) 12 (by decide), word_hi s _ 12 8 rfl rfl, e, divisor_nat mod.1]
  have kidsR : TopBatch.read s ((frame f).toNat + 16) = (frame (2*f)).toNat := by
    rw [read_frame s (by omega) 16 (by decide), fw.left]
  have fr := h.mem.fresh f (by omega) le_rfl
  let g : HT3.Loop.Layout :=
    ⟨(frame f).toNat, listStart q f, c f, outStart q f, cap f, (frame (2*f)).toNat,
      outStart q (2*f), ysL.length, outStart q (2*f+1), ysR.length,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by unfold outStart; omega⟩, ⟨by unfold outStart; omega, by unfold outStart; omega⟩,
      ⟨by unfold outStart; omega, by unfold outStart; omega, by unfold outStart; omega⟩,
      ⟨by unfold outStart; omega, by unfold outStart; omega, by unfold outStart; omega⟩⟩
  refine ⟨g, rfl, rfl, rfl, rfl, rfl, rfl, lenL, lenR, ⟨⟨⟨by show 0x2060 ≤ (frame (f/2)).toNat; omega,
    by show (frame (f/2)).toNat % 8 = 0; omega,
    by show (frame (f/2)).toNat + 64 ≤ (frame f).toNat; omega⟩,
    ⟨by show (frame f).toNat % 8 = 0; omega, la⟩,
    by show listStart q f + 32 * (c f + cap f) ≤ listStart q f + 64 * cap f; omega,
    mod.1⟩, ?_, ?_, ?_, h.portsS, cp, ?_, ?_, kidsR, par, modR, h.mem.outW f (by omega) (by omega),
    fr.1, fr.2, outL, ?_, ?_, ?_, spanL, ?_⟩⟩
  · rw [h.ptr]; exact frame_w (by omega)
  · rw [h.ptr, h.x6]; exact frame_ne_one lo (by omega)
  · rw [h.mode]; decide
  · show TopBatch.read s (frame f).toNat = listStart q f
    rw [read_start s (by omega), h.heap.start f (by omega) (by omega)]
  · show TopBatch.read s ((frame f).toNat + 4) = listStart q f + 32 * c f
    rw [read_end s (by omega), h.heap.finish f (by omega) le_rfl (by omega)]
  · exact usedL
  · show TopBatch.read s ((frame (2*f)).toNat + 112) = outStart q (2*f+1)
    rw [show (frame (2*f)).toNat + 112 = (frame (2*f+1)).toNat + 48 by omega]; exact outR
  · show TopBatch.read s ((frame (2*f)).toNat + 116) = outStart q (2*f+1) + 4 * ysR.length
    rw [show (frame (2*f)).toNat + 116 = (frame (2*f+1)).toNat + 52 by omega]; exact usedR
  · exact spanR
end
#print axioms child_facts
#print axioms JAt.input
end Alias29.U2752.SignerLog.HT3Walk
