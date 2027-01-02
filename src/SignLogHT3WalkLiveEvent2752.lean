import SignLogHT3WalkMatchInsert2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open TopSeek (loc Kept)
variable {im : Image} {b : Word} {r s u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j k x q : Nat}

theorem child_ne {j' : Nat} (y : Nat) (np : j' ≠ j/2) :
    drawChild j' y ≠ j ∧ otherChild j' y ≠ j := by
  unfold drawChild otherChild; constructor <;> omega

theorem JoinOk.transport {j' : Nat} (h : JoinOk r c st cur j') (ne : j' ≠ j) (np : j' ≠ j/2)
    (n : Nat) (w : Word) :
    JoinOk r (Function.update c j n) st (Function.update cur j w) j' := by
  obtain ⟨d, o⟩ := child_ne (j := j) (st j') np
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · rw [Function.update_of_ne o]; exact h.other
  · rw [Function.update_of_ne ne] at z; rw [Function.update_of_ne d]; exact h.drawn z
  · rw [Function.update_of_ne ne] at z ⊢; rw [Function.update_of_ne d]; exact h.suspended z

theorem frame_ne_one {j : Nat} (lo : 2 ≤ j) (hj : j < 824) : frame j ≠ frame 1 := by
  intro e; have := congrArg BitVec.toNat e
  rw [frame_nat (by omega), frame_nat (by decide)] at this; omega

theorem Inv.of_match {p : Point} {w : Word} (inv : Inv b r M p s c st cur)
    (lo : 2 ≤ j) (hj : j < 412) (path : OnPath st j)
    (above : ∀ a, Anc a j → cur a = 0 ∧ (2 ≤ a → c a < cap a))
    (others : ∀ j', 1 ≤ j' → j' < 412 → j' ≠ j → JoinOk r c st cur j')
    (ro : c (otherChild j (st j)) = owed (st j))
    (rc : c (drawChild j (st j)) = st j / 2 + 1)
    (vpc : v.pc = loc b 18) (x4 : v.getReg .x4 = frame j)
    (regs : ∀ i, i ∉ storeScratch → i ∉ TopSeek.scratch → v.getReg i = s.getReg i)
    (hv : Heap r v (Function.update c j (c j + 1)) st (Function.update cur j w))
    (rv : Records v) (hq1 : 1 ≤ q) (hq : q ≤ owed (st j))
    (wN : w.toNat = listStart r (otherChild j (st j)) + 32 * q) :
    Inv b r M (.resume j) v (Function.update c j (c j + 1)) st (Function.update cur j w) := by
  have pj : 1 ≤ j/2 := by omega
  have pAnc : Anc (j/2) j := ⟨1, le_rfl, by simp, pj⟩
  obtain ⟨pcur, _⟩ := above (j/2) pAnc
  have pOk := others (j/2) pj (by omega) (by omega)
  have child : j = drawChild (j/2) (st (j/2)) := by
    have := path 0 (by simp; omega); simpa using this
  have pOther : otherChild (j/2) (st (j/2)) ≠ j := by
    have hc := child; unfold drawChild at hc; unfold otherChild; omega
  have o2 : 2*j ≤ otherChild j (st j) := by unfold otherChild; omega
  have d2 : 2*j ≤ drawChild j (st j) := by unfold drawChild; omega
  have wne : w ≠ 0 := by
    intro e; rw [e] at wN
    have := inv.shape.listLo (otherChild j (st j)) (by omega) (by unfold otherChild; omega)
    simp at wN <;> omega
  refine ⟨inv.shape, hv, fun i hi => ?_, inv.rootReg, inv.ports, ?_, vpc, x4,
    ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega,
      fun _ h => by cases h; exact lo⟩, path, ?_, ?_, ?_, ?_, rv⟩
  · rw [regs i (kept_store hi) (kept_safe hi)]; exact inv.regs i hi
  · rw [regs .x7 (by decide) (by decide)]; exact inv.mode
  · intro a ha
    have ne : a ≠ j := ne_of_lt ha.lt
    obtain ⟨h1, h2⟩ := above a ha
    exact ⟨by rw [Function.update_of_ne ne]; exact h1,
      fun h => by rw [Function.update_of_ne ne]; exact h2 h⟩
  · rw [Function.update_of_ne (by omega)]; exact inv.fresh
  · intro j' j1 j2 hx
    have np : j' ≠ j/2 := hx j rfl
    by_cases e : j' = j
    · subst e
      refine ⟨by rw [Function.update_of_ne (by omega)]; exact ro,
        fun z => absurd (by rw [Function.update_self] at z; exact z) wne,
        fun _ => ⟨by rw [Function.update_of_ne (by omega)]; exact rc,
          q, hq1, hq, by rw [Function.update_self]; exact wN⟩⟩
    · exact (others j' j1 j2 e).transport e np _ _
  · intro k' hk'
    cases hk'
    have cnt := pOk.drawn pcur
    rw [← child] at cnt
    refine ⟨by rw [Function.update_of_ne pOther]; exact pOk.other, child, ?_,
      by rw [Function.update_of_ne (by omega)]; exact pcur⟩
    rw [Function.update_self]; omega

theorem joinCost_suspend (hx : x < stepCap j) {y : Word} (hy : y ≠ 0)
    (hp : pos r j x y = q) :
    joinCost r j x y + stepCost x = joinCost r j x 0 + 4 * (owed x - q) := by
  unfold joinCost
  simp only [if_neg hy, if_true, Nat.add_zero, hp]
  have m := stepSum_mono (Nat.succ_le_of_lt hx)
  unfold stepLeft
  rw [stepSum_succ] at m ⊢
  omega

theorem pos_of {y : Word} (h : y.toNat = listStart r (otherChild j x) + 32 * q) : pos r j x y = q := by
  unfold pos; rw [h]; omega

theorem Inv.resume_match (inv : Inv b r M (.resume k) s c st cur)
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
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 89 + 7 * c (k/2) + 4 * (i + 1) ∧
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
  obtain ⟨v, kk, path, hkk, vpc, x4v, regs, hv, rv⟩ :=
    match_insert seekCode tips twins inv.shape hu (inv.records.of_mem kp.mem) ports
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
  refine ⟨v, 6 + (n + (5 + (60 + kk))), .steps run0 (.steps run path), by omega, inv', ?_, ?_⟩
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
end
section
open TopSeek (loc Span Kept word)
variable {im : Image} {b : Word} {r s u : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x : Nat}

theorem other_frame (hj : j < 2^30) (i : Word) :
    frame (2*j) + (TopSeek.offset i ^^^ 64) = frame (2*j + 1 - i.toNat % 2) := by
  have o := offset_nat i
  rcases Nat.mod_two_eq_zero_or_one i.toNat with h | h
  · have e : TopSeek.offset i = 0 := by apply BitVec.eq_of_toNat_eq; rw [o, h]; rfl
    rw [e, show (0 : Word) ^^^ 64 = 64 by decide, h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, frame_nat (by omega), frame_nat (by omega)]
    rw [show (64 : Word).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  · have e : TopSeek.offset i = 64 := by apply BitVec.eq_of_toNat_eq; rw [o, h]; rfl
    rw [e, show (64 : Word) ^^^ 64 = 0 by decide, h, show 2*j+1-1 = 2*j by omega]
    exact BitVec.add_zero _

theorem join_dispatch_raw (code : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (hj : j < 2^30)
    (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) :
    ∃ a t, Steps im s 6 6 a ∧ Kept s a ∧ (∀ k, TopSeek.field a k = word s (frame j) k) ∧
      Steps im a (TopSeek.joinCost a) (TopSeek.joinCost a) t ∧
      t.pc = loc b (TopSeek.joinPC a) ∧ Kept s t ∧
      (TopSeek.live a || TopSeek.batch a = true → t.getReg .x4 = frame j) ∧
      t.getReg .x9 = frame (2*j + (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x8 = frame (2*j + 1 - (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x13 = word s (frame j) 24 ∧
      t.getReg .x14 = TopSeek.side (word s (frame j) 24) ∧
      (TopSeek.live a = true → t.getReg .x16 = word s (frame j) 28) := by
  have rootF : TopSeek.root s = false := by rw [TopSeek.root, ptr]; simpa using nr
  have fullF : TopSeek.full s = false := by unfold TopSeek.full TopSeek.field; rw [ptr, space]; rfl
  have ne : frame (2*j) ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e; rw [frame_nat (by omega)] at this; simp at this
  have tipF : TopSeek.tip s = false := by rw [TopSeek.tip, TopSeek.field, ptr, left]; simpa using ne
  obtain ⟨a, visit, here, frm, keep⟩ := TopSeek.seek code pc (ptr.symm ▸ span)
  simp only [TopSeek.seekPC, TopSeek.seekCost, rootF, fullF, tipF, Bool.false_eq_true,
    if_false] at visit here
  have same (k : Nat) : TopSeek.field a k = word s (frame j) k := by
    rw [TopSeek.field, frm, ptr, word, word, MachineState.getMem, MachineState.getMem, keep.mem]
  obtain ⟨t, run, next, out⟩ := TopSeek.join code here (by rw [frm, ptr]; exact span)
  refine ⟨a, t, visit, keep, same, run, next, keep.trans out.toKept,
    fun h => by
      have flag : (TopSeek.live a || TopSeek.batch a) = true := by simpa using h
      rw [out.frame, if_pos flag, frm, ptr],
    by rw [out.drawn, TopSeek.draw, same, same, left, child_frame hj],
    by rw [out.partner, TopSeek.other, same, same, left, other_frame hj],
    by rw [out.step, same], by rw [out.bit, same],
    fun _ => out.cursor.trans (same 28)⟩

theorem live_dispatch (code : CodeAt im b TopSeek.code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = frame j) (nr : frame j ≠ s.getReg .x6) (hj : j < 2^30)
    (span : Span (frame j) 64)
    (space : (word s (frame j) 4).ult (word s (frame j) 8) = true)
    (left : word s (frame j) 16 = frame (2*j)) {w : Word} (cursor : word s (frame j) 28 = w)
    (wne : w ≠ 0) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = loc b 24 ∧ Kept s t ∧ t.getReg .x4 = frame j ∧
      t.getReg .x9 = frame (2*j + (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x8 = frame (2*j + 1 - (word s (frame j) 24).toNat % 2) ∧
      t.getReg .x13 = word s (frame j) 24 ∧
      t.getReg .x14 = TopSeek.side (word s (frame j) 24) ∧ t.getReg .x16 = w := by
  obtain ⟨a, t, visit, _, same, run, next, kp, fx4, x9, x8, x13, x14, fx16⟩ :=
    join_dispatch_raw code pc ptr nr hj span space left
  have liveT : TopSeek.live a = true := by rw [TopSeek.live, same, cursor]; simpa using wne
  simp only [TopSeek.joinCost, TopSeek.joinPC, liveT, if_true] at run next
  exact ⟨t, visit.trans run, next, kp, fx4 (by simp [liveT]), x9, x8, x13, x14,
    (fx16 liveT).trans cursor⟩

theorem Inv.live_range (inv : Inv b r M (.seek j) s c st cur) (code : CodeAt im b TopSeek.code)
    (lo : 2 ≤ j) (hj : j < 412) (live : cur j ≠ 0) (room : c j < cap j) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = loc b 24 ∧ Kept s t ∧
      AtRange r t j (st j) (pos r j (st j) (cur j)) ∧
      1 ≤ pos r j (st j) (cur j) ∧ pos r j (st j) (cur j) ≤ owed (st j) := by
  have fk := frame_nat (j := j) (by omega)
  have ptr : s.getReg .x4 = frame j := inv.ptr
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have span : Span (frame j) 64 := frame_span (by omega)
  have left : word s (frame j) 16 = frame (2*j) := by
    rw [word_lo s _ 16 rfl rfl, lo32,
      inv.heap.static inv.shape (by omega) (by omega) 16 (by decide) (by decide) (by decide) (by decide)]
    have l := inv.shape.left j (by omega) (by omega)
    rw [lo32, if_pos hj] at l; exact l
  have endN : (word s (frame j) 4).toNat = listStart r j + 32 * c j := by
    rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
      ← inv.heap.finish j lo (by omega)]; rfl
  have limN : (word s (frame j) 8).toNat = listStart r j + 32 * cap j := by
    rw [word_lo s _ 8 rfl rfl, lo32,
      inv.heap.static inv.shape (by omega) (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
    exact inv.shape.limit j lo (by omega)
  have space : (word s (frame j) 4).ult (word s (frame j) 8) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [endN, limN]; omega
  have ok := inv.joinOk j (by omega) hj (fun _ h => by cases h)
  obtain ⟨_, i, i1, i2, curN⟩ := ok.suspended live
  have pq : pos r j (st j) (cur j) = i := pos_of curN
  have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  have xlt : st j < stepCap j :=
    step_lt_cap hj (by rw [← ok.other]; exact inv.heap.bound _ o2 o3)
  have sc : stepCap j ≤ 2*7183+1 := by have := cap_small (2*j); unfold stepCap; omega
  have stepN : (word s (frame j) 24).toNat = st j := by
    rw [inv.heap.step j (by omega) hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t, run, tpc, keep, x4, x9, x8, x13, x14, x16⟩ :=
    live_dispatch code inv.pc ptr (by rw [x6]; exact (frame_ne_one lo (by omega))) (by omega) span
      space left (inv.heap.cursor j (by omega) hj) live
  refine ⟨t, run, tpc, keep, ⟨x4, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
  · rw [x9, stepN]; rfl
  · rw [x8, stepN]; rfl
  · rw [x13, inv.heap.step j (by omega) hj]
  · rw [x14, TopSeek.side, BitVec.toNat_and, stepN, show (1 : Word).toNat = 1 from rfl,
      Nat.and_one_is_mod]
  · rw [x16, curN, pq]

theorem joinCost_live (hx : x < stepCap j) {y : Word} (hy : y ≠ 0) {q : Nat}
    (hp : pos r j x y = q) :
    joinCost r j (x+1) 0 + 220 + 4 * (owed x - q) = joinCost r j x y := by
  unfold joinCost
  simp only [if_neg hy, if_true, Nat.add_zero, hp]
  omega

theorem joinCost_move {y y' : Word} (hy : y ≠ 0) (hy' : y' ≠ 0) {q q' : Nat}
    (hp : pos r j x y = q) (hp' : pos r j x y' = q') (le : q ≤ q') (le' : q' ≤ owed x) :
    joinCost r j x y' + 4 * (q' - q) ≤ joinCost r j x y := by
  unfold joinCost
  simp only [if_neg hy, if_neg hy', hp, hp']
  omega

theorem Inv.live_exhaust (inv : Inv b r M (.seek j) s c st cur)
    (code : CodeAt im b TopSeek.code) (lo : 2 ≤ j) (hj : j < 412) (live : cur j ≠ 0)
    {t0 : MachineState} (run0 : Steps im s 15 15 t0) (keep0 : Kept s t0)
    (at24 : AtRange r t0 j (st j) (pos r j (st j) (cur j)))
    {n : Nat} (run : Steps im t0 n n u) (keep : Kept t0 u) (pc : u.pc = loc b 51)
    (x4 : u.getReg .x4 = t0.getReg .x4) (x13 : u.getReg .x13 = t0.getReg .x13)
    (hn : n = 11 + 4 * (owed (st j) - pos r j (st j) (cur j))) :
    ∃ v o, Steps im s o o v ∧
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
  obtain ⟨v, run2, vpc, x4v, regs, x7v, hv, recv⟩ :=
    inv.advance code (j := j) (by omega) hj pc kp (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) (by omega)
  refine ⟨v, 15 + n + 4, (run0.trans run).trans run2, ⟨inv.shape, hv, ?_, inv.rootReg, inv.ports,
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

theorem Inv.live_match (inv : Inv b r M (.seek j) s c st cur)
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
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 98 + 7 * c j + 4 * (i + 1) ∧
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
  obtain ⟨v, kk, path, hkk, vpc, x4v, regs, hv, rv⟩ :=
    match_insert seekCode tips twins inv.shape hu (inv.records.of_mem kp.mem) ports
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
  refine ⟨v, 15 + (n + (5 + (60 + kk))), .steps run0 (.steps run path), by omega, inv', ?_, ?_⟩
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
end
#print axioms live_dispatch
#print axioms Inv.live_range
#print axioms Inv.live_exhaust
#print axioms Inv.live_match
end Alias29.U2752.SignerLog.HT3Walk
