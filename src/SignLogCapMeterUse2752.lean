import Top2752ScanUseTight
import SignLogCapMeterLoop2752

/-! Exact cycles in the turns induction of Top2752ScanUseTight.
See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.Top.Mem.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {im : Image} {b : Word}

private theorem bind_flat {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun im s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun im t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun im s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

theorem fresh_turn1 (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {F le re : List Ent}
    {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
    (hP : 2 ≤ P) (hP2 : P < 412)
    {t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat}
    (h : CombAt T P F le re lx ly cx cy Lu Ru t es out) (pc : t.pc = TopCombine.loc b 240)
    (room : out.length < HT3.Frames.capacity P) (fresh : es.length < 2 * HT3.Frames.capacity P)
    (hi : i < Lu.length) (hj : j < Ru.length)
    (x17 : t.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]))
    (x18 : t.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]))
    (x29 : t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * (j + 1))) :
    SimRun im t (askB P le re (Lu[i], Ru[j])) (43 + (7 * es.length + 8) + 7)
      (fun u e cost => CombAt T P F le re lx ly cx cy Lu Ru u (es ++ [e]) (out ++ [es.length]) ∧
        e.li = Lu[i] ∧ e.ri = Ru[j] ∧
        u.getReg .x29 = t.getReg .x29 ∧ u.getReg .x31 = t.getReg .x31 ∧
        RegsPreserved tipRegs t u ∧ (∀ p, Away P p → u.getMem p = t.getMem p) ∧
        ((u.pc = TopCombine.loc b 324 ∧ out.length + 1 < HT3.Frames.capacity P) ∨
          (u.pc = TopCombine.loc b 351 ∧ out.length + 1 = HT3.Frames.capacity P)) ∧
        ExactCost cost ∧ cost.blocks = 1) := by
  have P8 : P < 824 := by omega
  have li := h.kl.idx _ (List.getElem_mem hi)
  have rj := h.kr.idx _ (List.getElem_mem hj)
  have bl := h.kl.node.bound
  have br := h.kr.node.bound
  have cl := h.kl.cap
  have cr := h.kr.cap
  have W := wideL P P8
  have W2 := wideL (2 * P) (by omega)
  have W3 := wideL (2 * P + 1) (by omega)
  have eX : (St.tip le).at' Lu[i] = le[Lu[i]].v := by
    show (le.getD Lu[i] default).v = _
    rw [List.getD_eq_getElem _ _ li]
  have eY : (St.tip re).at' Ru[j] = re[Ru[j]].v := by
    show (re.getD Ru[j] default).v = _
    rw [List.getD_eq_getElem _ _ rj]
  have pr := pair_idx c hP hP2 pc h.frame h.env.root h.mode h.env.ports
    (cc := 2 * HT3.Frames.capacity P) (by omega) h.node fresh h.st
    (h.env.statics (P / 2) (by omega) (by omega) (by omega)) h.env.tree
    (.tip le) (.tip re) (li := Lu[i]) (ri := Ru[j]) (by omega) (by omega) x17 x18
    (by rw [eX]; exact h.kl.node.small _ (List.getElem_mem li))
    (by rw [eY]; exact h.kr.node.small _ (List.getElem_mem rj))
    (by rw [eX]; exact (h.kl.node.slots _ li).lo) (by rw [eX]; exact (h.kl.node.slots _ li).hi)
    (by rw [eY]; exact (h.kr.node.slots _ rj).lo) (by rw [eY]; exact (h.kr.node.slots _ rj).hi)
  rw [← askB_eq] at pr
  refine pr.then_steps_var (M := 7) ?_
  rintro w e cost ⟨wpc, ins, w8, eli, eri, k, hk, rfl⟩ -
  have hw := h.ins hP hP2 ins (by rw [eli]; omega) (by rw [eri]; omega)
  have w29 := ins.regs .x29 (by decide)
  have w31 := ins.regs .x31 (by decide)
  have cur := hw.cursor hP hP2 room hi (Nat.succ_le_of_lt hj) (w29.trans x29) (w31.trans x31)
  obtain ⟨u, run, upc, regs2, saved, -, -⟩ :=
    TopCombine.reuse c.batch.combine (wpc.trans (dest2 b)) cur.writable
  rw [w8, show slotAt P es.length = TopBatch.w (ptrP P es.length) from rfl] at saved
  have len : (itemsOf w P out).length = out.length := by simp [itemsOf]
  have memE : u.mem = (TopBatch.put (TopBatch.put w (outAt P + 4 * out.length)
      (ptrP P es.length)) (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem := by
    rw [saved_put cur.ready saved]; simp only [TopBatch.Next.Layout.pos, len]; rfl
  have regsC : RegsPreserved clob w u :=
    fun r hr => regs2 r (fun hm => hr ((by decide : ∀ x ∈ [Reg.x8, .x9], x ∈ clob) r hm))
  have hu := hw.put2 hP hP2 room (l := es.length) (by simp) memE regsC
  have rem := cur.remaining
  rw [len] at rem
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have vpos : TopBatch.Valid (outAt P + 4 * out.length) := ⟨by omega, by omega⟩
  have vu : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  refine ⟨_, _, u, by split <;> omega, run, ⟨hu, eli, eri, (regs2 .x29 (by decide)).trans w29,
    (regs2 .x31 (by decide)).trans w31, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [regs2 r (fun hm => hr ((by decide : ∀ x ∈ [Reg.x8, .x9], x ∈ tipRegs) r hm)),
      ins.regs r hr]
  · rintro p ⟨nw, w1, w2⟩
    rw [getMem_of_mem memE, TopBatch.mem_other _ _ vu p (by omega),
      TopBatch.mem_other _ _ vpos p (by omega), ins.mem p nw]
  · by_cases ms : TopCombine.moreSpace w = true
    · exact .inl ⟨by rw [upc, if_pos ms], rem.mp ms⟩
    · refine .inr ⟨by rw [upc, if_neg ms], ?_⟩
      have h1 : ¬ (out.length + 1 < HT3.Frames.capacity P) := fun h => ms (rem.mpr h)
      omega
  · exact ⟨ExactCost.add (pair_charge k) (straight run), rfl⟩


structure UseOut (b : Word) (T : Leaves) (P : Nat) (F le re : List Ent)
    (lx ly : Nat → Ent → Nat × Nat) (cx cy : Nat) (Lu Ru : List Nat) (t u : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : u.pc = TopCombine.loc b 351
  comb : CombAt T P F le re lx ly cx cy Lu Ru u r.1 r.2
  grow : r.1.length ≤ F.length + r.2.length
  regs : RegsPreserved loopRegs t u
  mem : ∀ p, Away P p → u.getMem p = t.getMem p
  fair : ExactCost cost

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

theorem UseOut.pre {t t' u : MachineState} {r : List Ent × List Nat} {c0 c' : ExecCost}
    (h : UseOut b T P F le re lx ly cx cy Lu Ru t' u r c') (regs : RegsPreserved loopRegs t t')
    (mem : ∀ p, Away P p → t'.getMem p = t.getMem p) (f0 : ExactCost c0) :
    UseOut b T P F le re lx ly cx cy Lu Ru t u r (c0.add c') :=
  ⟨h.pc, h.comb, h.grow, regs.trans h.regs (fun _ e => e) (fun _ e => e),
    fun p hp => (h.mem p hp).trans (mem p hp), ExactCost.add f0 h.fair⟩

theorem use_tight (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) :
    ∀ (n : Nat) {t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat},
    turns Lu Ru i j ≤ n → CombAt T P F le re lx ly cx cy Lu Ru t es out →
    t.pc = TopCombine.loc b 324 → out.length < HT3.Frames.capacity P →
    es.length ≤ F.length + out.length → i < Lu.length → j ≤ Ru.length →
    t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i) →
    t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j) →
    SimRun im t (useB P le re F ((pairsFrom P le re Lu Ru i j).take
        (HT3.Frames.capacity P - out.length)) es out)
        (8 * turns Lu Ru i j + hitB P * (HT3.Frames.capacity P - out.length))
      (fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t u r cost ∧
        cost.blocks + out.length ≤ r.2.length) := by
  intro n
  induction n with
  | zero =>
    intro t es out i j hn _ _ _ _ hi hj _ _
    have := (turns_col (Ru := Ru) hi hj).1
    omega
  | succ n ih =>
    intro t es out i j hn h pc room grow hi hj x29 x31
    have P8 : P < 824 := by omega
    have fcap := h.fcap
    have plen := h.pre.length_le
    have hB : hitB P = 21 * HT3.Frames.capacity P + 74 := rfl
    have cur := h.cursor hP hP2 room hi hj x29 x31
    have len : (itemsOf t P out).length = out.length := by simp [itemsOf]
    obtain ⟨R0, hR0⟩ : ∃ R0, HT3.Frames.capacity P - out.length = R0 + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have eR : hitB P * (R0 + 1) = hitB P * R0 + hitB P := Nat.mul_succ _ _
    rw [hR0, eR]
    by_cases live : j < Ru.length
    · have tc := (turns_col (Lu := Lu) (Ru := Ru) hi hj).2
      have gd : Lu.getD i 0 = Lu[i] := List.getD_eq_getElem _ _ hi
      by_cases hit : TopCombine.label t .x29 = TopCombine.label t .x31
      · have ag := (label_iff hP hP2 h.kl h.kr i j hi live x29 x31).mp hit
        rw [pairs_hit live (by rw [gd]; exact ag), gd, List.take_succ_cons]
        obtain ⟨u, query, res⟩ := hit_step c.batch pc cur live hit
        have li := h.kl.idx _ (List.getElem_mem hi)
        have rj := h.kr.idx _ (List.getElem_mem live)
        have bl := h.kl.node.bound
        have br := h.kr.node.bound
        have cl := h.kl.cap
        have cr := h.kr.cap
        have W2 := wideL (2 * P) (by omega)
        have W3 := wideL (2 * P + 1) (by omega)
        have h17 : u.getReg .x17 = TopBatch.w (ptrP (2 * P) Lu[i]) := by
          rw [query.left]; congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1
        have h18 : u.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) Ru[j]) := by
          rw [query.right]; congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1
        have nodeU : Node u P es (joinLR P) (2 * HT3.Frames.capacity P) :=
          node_congr (fun p _ => getMem_of_mem query.mem p) h.node
        have agr (k : Nat) (hk : k < F.length) :
            TopCombine.agrees u (TopCombine.slot u k) ↔
              ((fun e : Ent => e.li == Lu[i] && e.ri == Ru[j]) F[k]) = true := by
          rw [h.pre.getElem hk]
          exact agrees_iff hP2 nodeU le_rfl h.small (by omega) (by omega) (by omega)
            query.start h17 h18
        rcases res with ⟨t1, k, run, kb, miss, pc1, cur1, mem1, regs1, x17, x18⟩ |
            ⟨t1, k, l, run, kb, lt, prev, ok, regs1, mem1, pcs⟩
        · -- no old record: a new one
          have kb' : k ≤ 7 * F.length + 16 := kb
          have fn : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = none :=
            findIdx_none _ F (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (miss k hk).2 ((agr k hk).mpr e)))
          rw [useB_new fn]
          have h1 := h.keep mem1 regs1
          have fresh := fresh_turn1 c hP hP2 h1 pc1 room (by omega) hi live
            (x17.trans (by congr 1; exact (kid_row hP2 (.inl rfl) h.kl i hi).1))
            (x18.trans (by congr 1; exact (kid_row hP2 (.inr rfl) h.kr j live).1))
            cur1.left cur1.right
          refine (SimRun.steps_then run (bind_flat
            (m₂ := 8 * turns Lu Ru i (j + 1) + hitB P * R0)
            (Q := fun u r cost => UseOut b T P F le re lx ly cx cy Lu Ru t1 u r cost ∧
              cost.blocks + out.length ≤ r.2.length)
            fresh ?_)).conseq (by omega) ?_
          · rintro t2 e c1 ⟨h2, -, -, x29b, x31b, regs2, mem2, pcs, fair1, blk1⟩ -
            have regsL : RegsPreserved loopRegs t1 t2 :=
              fun r hr => regs2 r (fun hm => hr (tip_loop r hm))
            rcases pcs with ⟨pc2, room2⟩ | ⟨pc2, full2⟩
            · have e0 : R0 = HT3.Frames.capacity P - (out ++ [es.length]).length := by
                simp; omega
              rw [e0]
              refine (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h2 pc2 (by simp; omega)
                (by simp; omega) hi (by omega)
                (x29b.trans cur1.left) (x31b.trans cur1.right)).conseq le_rfl ?_
              rintro u r c2 ⟨hl, hb⟩ _
              refine ⟨hl.pre regsL mem2 fair1, ?_⟩
              simp only [ExecCost.add, List.length_append, List.length_singleton] at hb ⊢
              omega
            · have e0 : R0 = 0 := by omega
              rw [e0, List.take_zero, useB_nil]
              refine (SimRun.of_steps_val (es ++ [e], out ++ [es.length]) (.refl t2)).conseq
                (Nat.zero_le _) ?_
              rintro u r c2 ⟨rfl, rfl, rfl⟩ -
              refine ⟨⟨pc2, h2, by simp; omega, regsL, mem2,
                ExactCost.add fair1 (by simp [ExactCost])⟩, ?_⟩
              simp only [ExecCost.add, List.length_append, List.length_singleton]
              omega
          · rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
            refine ⟨hl.pre (fun r hr => regs1 r (fun hm => hr (clob_loop r hm)))
              (fun p _ => getMem_of_mem mem1 p) (straight run), ?_⟩
            simp only [ExecCost.add] at hb ⊢
            omega
        · -- the first old record `l` is reused
          have kb' : k ≤ 7 * F.length + 16 := kb
          have lt : l < F.length := lt
          have fs : F.findIdx? (fun e => e.li == Lu[i] && e.ri == Ru[j]) = some l :=
            findIdx_some _ F l lt ((agr l lt).mp ok) (fun k hk => Bool.eq_false_iff.mpr
              (fun e => (prev k hk).2 ((agr k (by omega)).mpr e)))
          rw [useB_reuse fs]
          have mem1' : t1.mem = (TopBatch.put (TopBatch.put t (outAt P + 4 * out.length)
              (ptrP P l)) (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem := by
            rw [mem1]; simp only [TopBatch.Next.Layout.pos, len]; rfl
          have h1 := h.put2 hP hP2 room (l := l) (by omega) mem1' regs1
          have memA : ∀ p, Away P p → t1.getMem p = t.getMem p := fun p hp => by
            rw [getMem_of_mem mem1' p]; exact away_puts hP2 room _ _ hp
          have regsL : RegsPreserved loopRegs t t1 :=
            fun r hr => regs1 r (fun hm => hr (clob_loop r hm))
          rcases pcs with ⟨pc1, room1, x29', x31'⟩ | ⟨pc1, full1⟩
          · rw [len] at room1
            have e0 : R0 = HT3.Frames.capacity P - (out ++ [l]).length := by simp; omega
            rw [e0]
            refine (SimRun.steps_then run (ih (show turns Lu Ru i (j + 1) ≤ n by omega) h1 pc1
              (by simp; exact room1)
              (by simp; omega) hi (by omega) x29' x31')).conseq (by omega) ?_
            rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
            refine ⟨hl.pre regsL memA (straight run), ?_⟩
            simp only [ExecCost.add, List.length_append, List.length_singleton] at hb ⊢
            omega
          · rw [len] at full1
            have full1 : out.length + 1 = HT3.Frames.capacity P := full1
            have e0 : R0 = 0 := by omega
            rw [e0, List.take_zero, useB_nil]
            refine (SimRun.of_steps_val (es, out ++ [l]) run).conseq (by omega) ?_
            rintro u r cost ⟨rfl, rfl, rfl⟩ -
            exact ⟨⟨pc1, h1, by simp; omega, regsL, memA, straight run⟩, by simp⟩
      · -- the labels differ: the next column
        have ag : agree P (atE le Lu[i]) (atE re Ru[j]) = false :=
          Bool.eq_false_iff.mpr (fun e => hit ((label_iff hP hP2 h.kl h.kr i j hi live x29
            x31).mpr e))
        rw [pairs_miss live (by rw [gd]; exact ag)]
        obtain ⟨v, cmp, atNext, regs, mem, -, -, here⟩ :=
          TopBatch.Next.compare_one c.batch pc cur live
        rw [if_pos (bne_iff_ne.mpr hit)] at here
        have ih' := ih (show turns Lu Ru i (j + 1) ≤ n by omega)
          (h.keep mem regs) here room grow hi live atNext.left atNext.right
        rw [hR0, eR] at ih'
        refine (SimRun.steps_then cmp ih').conseq (by omega) ?_
        rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
        refine ⟨hl.pre (fun r hr => regs r (fun hm => hr (clob_loop r hm)))
          (fun p _ => getMem_of_mem mem p) (straight cmp), ?_⟩
        simp only [ExecCost.add] at hb ⊢
        omega
    · have stop : j = Ru.length := by omega
      subst stop
      obtain ⟨v, regs, mem, res⟩ := TopBatch.Next.end_row c.batch pc cur rfl
      have regsL : RegsPreserved loopRegs t v :=
        fun r hr => regs r (fun hm => hr (clob_loop r hm))
      rcases res with ⟨done, st, here, -⟩ | ⟨more, st, here, cur1⟩
      · have done : i + 1 = Lu.length := done
        have tt1 := (turns_col (Lu := Lu) (Ru := Ru) hi le_rfl).1
        rw [pairs_last le_rfl (by omega), List.take_nil, useB_nil]
        refine (SimRun.of_steps_val (es, out) st).conseq (by omega) ?_
        rintro u r cost ⟨rfl, rfl, rfl⟩ -
        exact ⟨⟨here, h.keep mem regs, grow, regsL, fun p _ => getMem_of_mem mem p,
          straight st⟩, by simp⟩
      · have tr := turns_row (Ru := Ru) more
        rw [pairs_row le_rfl more]
        have ih' := ih (show turns Lu Ru (i + 1) 0 ≤ n by omega)
          (h.keep mem regs) here room grow more (Nat.zero_le _) cur1.left cur1.right
        rw [hR0, eR] at ih'
        refine (SimRun.steps_then st ih').conseq (by omega) ?_
        rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
        refine ⟨hl.pre regsL (fun p _ => getMem_of_mem mem p) (straight st), ?_⟩
        simp only [ExecCost.add] at hb ⊢
        omega

#print axioms fresh_turn1
#print axioms use_tight

end Alias29.U2752.Top.Mem.Meter
