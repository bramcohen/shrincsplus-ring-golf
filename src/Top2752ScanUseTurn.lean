import Top2752ScanUseStep

/-!
# The combine of a join in recovery mode: the turns on a label hit

Status: proves the machine side of a combine turn whose labels agree, in both outcomes, and the
insertion of a new record with its output pointer; not shown: the loop over turns.

Statements.
* `hit_step`: at `right_out` (`TopCombine.loc b 324`) with a cursor at row `i`, column `j < n`
  and equal labels, the old-pair search either finds no record (`Skipped u r`) and stops at
  `matched` with the cursor at column `j + 1`, or finds record `l < r` first and appends it: the
  memory is the two stores of the append, and the run ends at `right_out` with the cursor at
  column `j + 1` or, when the output is full, at `filter`. `TopBatch.Next.step` gives the same
  turn without the cursor after a miss.
* `fresh_turn`: at `matched` in the combine state, the new record `e` for `(Lu[i], Ru[j])` is
  inserted and its pointer appended; the state then holds `es ++ [e]` and `out ++ [|es|]`, at
  `right_out` when the output has room and at `filter` when it is full. Words in `Away P`
  and registers outside `tipRegs` are kept. `fresh_turn_counted` also records the one HASH block.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false

variable {im : Image} {b : Word}

theorem put_congr {s u : MachineState} (h : u.mem = s.mem) (n v : Nat) :
    (TopBatch.put u n v).mem = (TopBatch.put s n v).mem := by
  simp only [TopBatch.put, WordMem.setWord32_eq, MachineState.setMem, MachineState.getMem, h]

private theorem trunc (x : Nat) : (TopBatch.w x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [TopBatch.w]

theorem saved_put {g : TopBatch.Next.Layout} {u t : MachineState} {xs : TopBatch.Items}
    (ready : TopBatch.Next.Ready g u xs)
    {x : Nat} (saved : TopCombine.Saved u t (TopBatch.w x)) :
    t.mem = (TopBatch.put (TopBatch.put u (g.pos xs) x) (g.f + 52) (g.pos xs + 4)).mem := by
  rw [saved.mem, TopCombine.inserted, ready.ctl.frame, ready.position,
    show TopBatch.w g.f + 52 = TopBatch.w (g.f + 52) from bv_ofNat_add _ _,
    show TopBatch.w (g.pos xs) + 4 = TopBatch.w (g.pos xs + 4) from bv_ofNat_add _ _,
    trunc, trunc]
  rfl

theorem dest2 (b : Word) : HT3.Matched.destination b 2 = TopCombine.loc b 342 := by
  unfold HT3.Matched.destination; simp

theorem hit_step (c : TopBatch.BatchImage im b) {g : TopBatch.Next.Layout} {s : MachineState}
    {xs : TopBatch.Items} {i j : Nat} (pc : s.pc = TopCombine.loc b 324)
    (h : TopBatch.Next.Cursor g s xs i j)
    (live : j < g.n) (hit : TopCombine.label s .x29 = TopCombine.label s .x31) :
    ∃ u, TopBatch.Next.Query g s u i j ∧
      ((∃ t k, Steps im s k k t ∧ k ≤ 7 * g.r + 16 ∧ TopCombine.Skipped u g.r ∧
          t.pc = TopCombine.loc b 240 ∧ TopBatch.Next.Cursor g t xs i (j + 1) ∧ t.mem = s.mem ∧
          RegsPreserved clob s t ∧ t.getReg .x17 = TopBatch.w (TopBatch.read s (g.row i)) ∧
          t.getReg .x18 = TopBatch.w (TopBatch.read s (g.col j))) ∨
       (∃ t k l, Steps im s k k t ∧ k ≤ 7 * g.r + 16 ∧ l < g.r ∧ TopCombine.Skipped u l ∧
          TopCombine.agrees u (TopCombine.slot u l) ∧ RegsPreserved clob s t ∧
          t.mem = (TopBatch.put (TopBatch.put s (g.pos xs) (g.a + 32 * l)) (g.f + 52)
            (g.pos xs + 4)).mem ∧
          ((t.pc = TopCombine.loc b 324 ∧ xs.length + 1 < g.cap ∧
              t.getReg .x29 = TopBatch.w (g.row i) ∧ t.getReg .x31 = TopBatch.w (g.col (j + 1))) ∨
            (t.pc = TopCombine.loc b 351 ∧ xs.length + 1 = g.cap)))) := by
  obtain ⟨v, cmp, atNext, regs, mem, left, right, here⟩ :=
    TopBatch.Next.compare_one c pc h live
  rw [if_neg (by rw [hit]; simp)] at here
  obtain ⟨u, openOld, lookup, st, start, last⟩ := TopCombine.old_start c.combine here
    atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
  rw [atNext.ready.ctl.frame, show TopBatch.w g.f + 0 = TopBatch.w g.f from BitVec.add_zero _,
    TopBatch.word_read, atNext.ready.data.start] at start
  rw [atNext.ready.ctl.frame,
    show TopBatch.w g.f + 44 = TopBatch.w (g.f + 44) from bv_ofNat_add _ _,
    TopBatch.word_read, atNext.ready.data.complete] at last
  have query : TopBatch.Next.Query g s u i j :=
    ⟨st.mem.trans mem, hit, st.ptrL.trans left, st.ptrR.trans right, start, last⟩
  have cur := atNext.advance st.kept st.mem
  have slots := g.slots.2
  have bound := g.array.2
  have valid : TopCombine.span (u.getReg .x8) (32 * g.r) := by
    rw [start, TopCombine.span, TopBatch.small (by omega), MEMORY_BYTES]
    exact ⟨g.slots.1, by omega⟩
  have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32 * g.r := by
    rw [last, start, TopBatch.small (by omega), TopBatch.small (by omega)]
  obtain ⟨t, k, run, upper, fixed, result⟩ :=
    TopCombine.oldPairs c.combine lookup g.r valid lim cur.writable
  have all := (cmp.trans openOld).trans run
  have kept : RegsPreserved clob s t :=
    (regs.trans st.kept (c := clob) (fun _ e => e) (by decide)).trans fixed
      (fun _ e => e) (by decide)
  refine ⟨u, query, ?_⟩
  rcases result with ⟨none, count, exit, same⟩ | ⟨l, lt, prev, ok, count, exit, save, _, _⟩
  · exact .inl ⟨t, _, all, by omega, none, exit, cur.advance fixed same,
      same.trans query.mem, kept, (fixed _ (by decide)).trans query.left,
      (fixed _ (by decide)).trans query.right⟩
  · have slotE : TopCombine.slot u l = TopBatch.w (g.a + 32 * l) := by
      rw [TopCombine.slot, start]; exact bv_ofNat_add _ _
    rw [slotE] at save
    have memE := saved_put cur.ready save
    have rest : t.mem = (TopBatch.put (TopBatch.put s (g.pos xs) (g.a + 32 * l)) (g.f + 52)
        (g.pos xs + 4)).mem := by
      rw [memE, put_congr (put_congr query.mem _ _) _ _]
    refine .inr ⟨t, _, l, all, by omega, lt, prev, ok, kept, rest, ?_⟩
    split at exit
    · rename_i openSlot
      refine .inl ⟨exit, cur.remaining.mp openSlot, (fixed _ (by decide)).trans cur.left, ?_⟩
      rw [fixed _ (by decide), cur.right]
    · rename_i full
      have room := cur.room
      have e2 : ¬ (xs.length + 1 < g.cap) := fun h => full (cur.remaining.mpr h)
      exact .inr ⟨exit, by omega⟩

#print axioms hit_step

/-- Words outside the combine's writes: the list area of frame `P`, its USED word, and its
output. -/
def Away (P : Nat) (p : Word) : Prop :=
  ¬ Writes P (2 * HT3.Frames.capacity P) p ∧
  (p.toNat + 8 ≤ 0x92000 + 64 * P + 40 ∨ 0x92000 + 64 * P + 56 ≤ p.toNat) ∧
  (p.toNat + 8 ≤ outAt P ∨ outAt P + 4 * HT3.Frames.capacity P ≤ p.toNat)

theorem fresh_turn1 (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {F le re : List Ent}
    {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat} (hP : 2 ≤ P) (hP2 : P < 412)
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
        Fair cost ∧ cost.blocks = 1) := by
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
  · exact ⟨Fair.add (fair_cost (by omega) (by omega)) (fair_steps run), rfl⟩

theorem fresh_turn_counted (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {F le re : List Ent}
    {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat} (hP : 2 ≤ P) (hP2 : P < 412)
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
        Fair cost ∧ cost.blocks = 1) :=
  fresh_turn1 c hP hP2 h pc room fresh hi hj x17 x18 x29 x31

theorem fresh_turn (c : HT3.Matched.Blocks im b) {T : Leaves} {P : Nat} {F le re : List Ent}
    {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat} (hP : 2 ≤ P) (hP2 : P < 412)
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
        Fair cost) := by
  exact (fresh_turn_counted c hP hP2 h pc room fresh hi hj x17 x18 x29 x31).conseq le_rfl
    (fun _ _ _ ⟨hu,li,ri,r29,r31,regs,mem,exit,fair,_⟩ _ =>
      ⟨hu,li,ri,r29,r31,regs,mem,exit,fair⟩)

#print axioms fresh_turn_counted
#print axioms fresh_turn

end Alias29.U2752.Top.Mem
