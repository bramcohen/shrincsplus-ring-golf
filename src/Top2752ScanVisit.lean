import Top2752ScanSep

/-!
# Visits to a subtree, and the live step of the fill loop

Status: defines what a visit to a subtree and a run of the fill loop leave, and proves the live
step of the loop (a join with a saved cursor); not shown: the drawing steps and the induction
(`Top2752ScanFill`).

Definitions.
* `twinWord b` = 1 if `b`, else 0: the value of x26 when twins have (not) been seen.
* `VisitOut base T S st E s t r`: after `r ← nextP T S st` from `s`, `t` keeps `Ctx`, the
  registers outside `visitRegs` and every word outside `Touch S`; `Rep t S r.2`; x26 is
  `twinWord (r.2.twins || E)` (`E` records twins elsewhere); the list grew by one iff `r.1`; and
  the machine is at `resume` with x4 = frame `S.top` if `r.1`, at `full` otherwise.
* `Visit im base T S V`: from seek at frame `S.top` with `Ctx`, `Rep` and x26 =
  `twinWord (st.twins || E)`, the machine simulates `nextP T S st` within `V` steps to `VisitOut`.
* `At base T P sl sr E s x`: seek at join `P` (with room, or the root) whose children `sl`, `sr`
  and cursor represent the `Half` `x`, and x26 = `twinWord (x.l.twins || x.r.twins || E)`.
* `FillOut base T P sl sr E s t y`: what a run of the fill loop leaves: as `VisitOut` for both
  children with the words of `sl`, `sr` and STEP/CUR of `P` the only changed words; on `y.1` the
  machine is at `matched` with x17, x18 the slots of the head `p` of `y.2.q` and the cursor at the
  tail; otherwise at `full` with the cursor at `y.2.q`.

Statement (`live_step`). From `At` with CUR ≠ 0: within `30 + 4·(sl.cap + sr.cap)` steps either the
queue is empty and the machine is back at seek with `At` for the same `x` and CUR = 0, or the
queue is `p :: q'` and `FillOut` holds for `(true, x)`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

abbrev Leaves := List (FieldTree.Node × FieldTree.Node × FieldTree.Node)

def twinWord (b : Bool) : Word := if b then 1 else 0

/-! ### Helpers -/

theorem getMem_of_mem {s t : MachineState} (h : t.mem = s.mem) (p : Word) :
    t.getMem p = s.getMem p := by
  unfold MachineState.getMem; rw [h]

theorem rep_node {m : MachineState} :
    ∀ (S : Shape) (st : St), Rep m S st → ∃ lr, Node m S.top st.es lr S.cap
  | .tip _, .tip _, h => ⟨tipLR, h⟩
  | .join j _ _, .join _ _ _ _ _, h => ⟨joinLR j, h.1⟩
  | .tip _, .join _ _ _ _ _, h => h.elim
  | .join _ _ _, .tip _, h => h.elim

theorem cap_top : ∀ (S : Shape), Wf S → HT3.Frames.capacity S.top = S.cap
  | .tip _, w => cap_tip w.1
  | .join _ _ _, w => capacity_eq w.1

theorem foot_out {i : Nat} (hi : i < 824) :
    ∀ (S : Shape), Wf S → i ∉ S.nodes → ∀ p, Foot S p → ¬ Area i p ∧ ¬ Buf p
  | .tip j, w, d, p, h => by
    have ne : j ≠ i := fun e => d (by rw [Shape.nodes, e]; exact List.mem_singleton_self i)
    exact own_area w.2 hi ne (by rw [cap_tip w.1]) h
  | .join j l r, w, d, p, h => by
    rcases h with h | h | h
    · have ne : j ≠ i := fun e => d (by rw [Shape.nodes, e]; exact List.mem_cons_self)
      exact own_area (by have := w.2.1; omega) hi ne (by rw [capacity_eq w.1]; exact le_rfl) h
    · exact foot_out hi l w.2.2.2.2.1
        (fun h' => d (List.mem_cons_of_mem _ (List.mem_append_left _ h'))) p h
    · exact foot_out hi r w.2.2.2.2.2
        (fun h' => d (List.mem_cons_of_mem _ (List.mem_append_right _ h'))) p h

theorem rep_keep24 {S : Shape} (w : Wf S) {P : Nat} (hP : P < 824) (d : P ∉ S.nodes)
    {m m' : MachineState} (same : ∀ p, p ≠ frameAt P 24 → m'.getMem p = m.getMem p) {st : St}
    (h : Rep m S st) : Rep m' S st :=
  Rep.congr S st (fun p hp => same p (fun e =>
    (foot_out hP S w d p hp).1 (Or.inr (Or.inl e)))) h

theorem Ctx.keep24 {m m' : MachineState} {T : Leaves} {P : Nat} (hP : P < 824) (h : Ctx m T)
    (regs : RegsPreserved visitRegs m m')
    (same : ∀ p, p ≠ frameAt P 24 → m'.getMem p = m.getMem p) : Ctx m' T := by
  have r (x : Reg) (hx : x ∉ visitRegs) : m'.getReg x = m.getReg x := regs x hx
  have f24 := frame_nat hP (show 24 < 64 by decide)
  refine ⟨⟨(r _ (by decide)).trans h.ports.mode, (r _ (by decide)).trans h.ports.src,
      (r _ (by decide)).trans h.ports.bytes, (r _ (by decide)).trans h.ports.dst,
      (r _ (by decide)).trans h.ports.radix⟩,
    (r _ (by decide)).trans h.root, (r _ (by decide)).trans h.mode, ?_, ?_, ?_⟩
  · rw [same _ (fun e => by
      have := congrArg BitVec.toNat e
      rw [f24] at this; simp at this; omega)]
    exact h.tree
  · intro i h1 h2
    refine static_congr (fun off ho => same _ (fun e => ?_)) (h.statics i h1 h2)
    have o : off = 8 ∨ off = 16 ∨ off = 32 ∨ off = 40 := by simpa using ho
    have := congrArg BitVec.toNat e
    rw [f24, frame_nat h2 (by omega)] at this
    omega
  · intro j h1 h2
    exact leaf_keep (by unfold leafOf; split <;> omega)
      (fun p lo hi => same p (fun e => by rw [e, f24] at hi; omega)) (h.leaves j h1 h2)

/-! ### Interfaces -/

variable {im : Image} {base : Word}

/-- The cost of a run: at most 4 cycles a step plus 130 per hash block, and at most one block a
step. -/
def Fair (c : ExecCost) : Prop := c.cycles ≤ 4 * c.steps + 130 * c.blocks ∧ c.blocks ≤ c.steps

theorem Fair.add {a b : ExecCost} (ha : Fair a) (hb : Fair b) : Fair (a.add b) := by
  unfold Fair at *; simp only [ExecCost.add]; omega

theorem cycles_le {s t : MachineState} {k cyc : Nat} (h : Steps im s k cyc t) : cyc ≤ 4 * k := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have : instructionCycles i ≤ 4 := by unfold instructionCycles; split <;> omega
    omega

theorem fair_zero : Fair ⟨0, 0, 0, 0⟩ := ⟨Nat.zero_le _, le_rfl⟩

theorem fair_steps {s t : MachineState} {k cyc : Nat} (h : Steps im s k cyc t) :
    Fair ⟨k, cyc, 0, 0⟩ := by
  have := cycles_le h; unfold Fair; dsimp only; omega

structure VisitOut (base : Word) (T : Leaves) (S : Shape) (st : St) (E : Bool)
    (s t : MachineState) (r : Bool × St) : Prop where
  ctx : Ctx t T
  regs : RegsPreserved visitRegs s t
  mem : ∀ p, ¬ Touch S p → t.getMem p = s.getMem p
  rep : Rep t S r.2
  twins : t.getReg .x26 = twinWord (r.2.twins || E)
  len : r.2.es.length = if r.1 then st.es.length + 1 else st.es.length
  done : r.1 = true → t.pc = loc base 18 ∧ t.getReg .x4 = addr S.top
  fail : r.1 = false → t.pc = loc base 159

def Visit (im : Image) (base : Word) (T : Leaves) (S : Shape) (V : Nat) : Prop :=
  ∀ (s : MachineState) (st : St) (E : Bool), s.pc = base → s.getReg .x4 = addr S.top →
    Ctx s T → Rep s S st → s.getReg .x26 = twinWord (st.twins || E) →
    SimRun im s (nextP T S st) V (fun t r c => VisitOut base T S st E s t r ∧ Fair c)

/-- Frame `P` can be extended: the root, or a join below its cap. -/
def Open (m : MachineState) (P : Nat) : Prop :=
  P = 1 ∨ (2 ≤ P ∧ ∃ n, endOf m P = (lists P).toNat + 32 * n ∧ n < Uniform2752.Top.cap P)

structure At (base : Word) (T : Leaves) (P : Nat) (sl sr : Shape) (E : Bool) (s : MachineState)
    (x : Half) : Prop where
  pc : s.pc = base
  frame : s.getReg .x4 = addr P
  ctx : Ctx s T
  left : Rep s sl x.l
  right : Rep s sr x.r
  cursor : Cursor s P x.l x.r x.s x.q
  twins : s.getReg .x26 = twinWord (x.l.twins || x.r.twins || E)
  room : Open s P

structure FillOut (base : Word) (T : Leaves) (P : Nat) (sl sr : Shape) (E : Bool)
    (s t : MachineState) (y : Bool × Half) : Prop where
  ctx : Ctx t T
  regs : RegsPreserved visitRegs s t
  mem : ∀ p, ¬ Touch sl p → ¬ Touch sr p → p ≠ frameAt P 24 → t.getMem p = s.getMem p
  left : Rep t sl y.2.l
  right : Rep t sr y.2.r
  twins : t.getReg .x26 = twinWord (y.2.l.twins || y.2.r.twins || E)
  hit : y.1 = true → ∃ p q', y.2.q = p :: q' ∧ t.pc = loc base 99 ∧ t.getReg .x4 = addr P ∧
    t.getReg .x17 = slotAt (2 * P) p.1 ∧ t.getReg .x18 = slotAt (2 * P + 1) p.2 ∧
    p.1 < y.2.l.es.length ∧ p.2 < y.2.r.es.length ∧ Cursor t P y.2.l y.2.r y.2.s q'
  miss : y.1 = false → t.pc = loc base 159 ∧ Cursor t P y.2.l y.2.r y.2.s y.2.q ∧ y.2.q = []

theorem FillOut.trans {T : Leaves} {P : Nat} {sl sr : Shape} {E : Bool} {s u t : MachineState}
    {y : Bool × Half} (regs : RegsPreserved visitRegs s u)
    (mem : ∀ p, ¬ Touch sl p → ¬ Touch sr p → p ≠ frameAt P 24 → u.getMem p = s.getMem p)
    (h : FillOut base T P sl sr E u t y) : FillOut base T P sl sr E s t y :=
  ⟨h.ctx, regs.trans h.regs (fun _ h => h) (fun _ h => h),
    fun p a b c => (h.mem p a b c).trans (mem p a b c), h.left, h.right, h.twins, h.hit, h.miss⟩

/-! ### Seek at a join -/

theorem seek_at (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {s : MachineState}
    (pc : s.pc = base) (hP2 : P < 412) (p4 : s.getReg .x4 = addr P) (ctx : Ctx s T)
    (o : Open s P) :
    ∃ u k, Steps im s k k u ∧ k ≤ 6 ∧ u.pc = loc base 6 ∧ u.getReg .x4 = addr P ∧ TopSeek.Kept s u := by
  rcases o with rfl | ⟨h2, n, fin, lt⟩
  · obtain ⟨u, run, upc, u4, k⟩ := seek_root c pc p4 ctx.root
    exact ⟨u, 1, run, by decide, upc, u4, k⟩
  · obtain ⟨u, run, upc, u4, k⟩ := seek_join c pc h2 hP2 p4 ctx.root (ctx.statics P (by omega)
      (by omega)) fin lt
    exact ⟨u, 6, run, le_rfl, upc, u4, k⟩

theorem open_keep {m m' : MachineState} {P : Nat} (same : m'.getMem (addr P) = m.getMem (addr P))
    (h : Open m P) : Open m' P := by
  rcases h with h | ⟨h2, n, fin, lt⟩
  · exact Or.inl h
  · refine Or.inr ⟨h2, n, ?_, lt⟩
    rw [endOf, half, show frameAt P 0 = addr P by simp [frameAt], same]
    rw [endOf, half, show frameAt P 0 = addr P by simp [frameAt]] at fin
    exact fin

/-! ### The live step -/

theorem live_step (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    {E : Bool} {s : MachineState} {x : Half} (hP : 1 ≤ P) (hP2 : P < 412) (wl : Wf sl)
    (wr : Wf sr) (tl : sl.top = 2 * P) (tr : sr.top = 2 * P + 1) (dl : P ∉ sl.nodes)
    (dr : P ∉ sr.nodes) (a : At base T P sl sr E s x) (live : curOf s P ≠ 0) :
    ∃ u n, Steps im s n n u ∧ n ≤ 30 + 4 * (sl.cap + sr.cap) ∧
      ((x.q = [] ∧ At base T P sl sr E u x ∧ curOf u P = 0 ∧ RegsPreserved visitRegs s u ∧
          (∀ p, p ≠ frameAt P 24 → u.getMem p = s.getMem p)) ∨
        (x.q ≠ [] ∧ FillOut base T P sl sr E s u (true, x))) := by
  obtain ⟨lenL, lenR, cur⟩ := a.cursor
  rcases cur with ⟨c0, -, -⟩ | ⟨t, k, hs, st, hk, hc, hq⟩
  · exact absurd c0 live
  obtain ⟨u0, k0, run0, hk0, pc0, u04, kp0⟩ := seek_at c a.pc hP2 a.frame a.ctx a.room
  have m0 := getMem_of_mem kp0.mem
  have cur0 : curOf u0 P = curOf s P := by rw [curOf, curOf, half, half, m0]
  have st0 : stepOf u0 P = t := by rw [stepOf, half, m0]; exact st
  obtain ⟨u1, run1, pc1, kp1, hv⟩ := live_have c pc0 hP hP2 u04
    ((kp0.regs .x7 (by decide)).trans a.ctx.mode)
    (static_congr (fun off _ => m0 _) (a.ctx.statics P hP (by omega))) (by rw [cur0, st0, hc])
  rw [st0] at hv
  have m1 (p : Word) : u1.getMem p = s.getMem p := (getMem_of_mem kp1.mem p).trans (m0 p)
  have st1 : stepOf u1 P = t := by rw [stepOf, half, m1]; exact st
  have rl1 : Rep u1 sl x.l := Rep.congr sl x.l (fun p _ => m1 p) a.left
  have rr1 : Rep u1 sr x.r := Rep.congr sr x.r (fun p _ => m1 p) a.right
  obtain ⟨lX, nX⟩ := rep_node sl x.l rl1
  obtain ⟨lY, nY⟩ := rep_node sr x.r rr1
  rw [tl] at nX
  rw [tr] at nY
  obtain ⟨u, n, run2, hn, u4, regs2, mem2, res⟩ := partner_step c pc1 hP hP2 hv nX nY
    (by rw [← tl, cap_top sl wl]) (by rw [← tr, cap_top sr wr])
    (by rw [lenL, hs]; omega) (by rw [lenR, hs]) hk
  have bX := nX.bound
  rw [lenL, hs] at bX
  have kl : partners t ≤ sl.cap := by unfold partners; omega
  have sv : ∀ r ∈ TopSeek.scratch, r ∈ visitRegs := fun r h => by
    simp only [visitRegs, List.mem_append]; exact Or.inr h
  have regsU : RegsPreserved visitRegs s u :=
    (kp0.regs.trans kp1.regs sv sv).trans regs2 (fun _ h => h) sv
  have memU (p : Word) (hp : p ≠ frameAt P 24) : u.getMem p = s.getMem p := (mem2 p hp).trans (m1 p)
  have ctxU : Ctx u T := Ctx.keep24 (by omega) a.ctx regsU memU
  have x26 : u.getReg .x26 = s.getReg .x26 :=
    (regs2 .x26 (by decide)).trans ((kp1.regs .x26 (by decide)).trans (kp0.regs .x26 (by decide)))
  refine ⟨u, k0 + 9 + n, (run0.trans run1).trans run2, by omega, ?_⟩
  rcases res with ⟨qe, upc, stu, cuu⟩ | ⟨p, q', qe, p1, p2, pi, upc, stu, cuu, u17, u18, q'e⟩
  · rw [← hq] at qe
    refine Or.inl ⟨qe, ⟨upc, u4, ctxU, rep_keep24 wl (by omega) dl memU a.left,
      rep_keep24 wr (by omega) dr memU a.right, ⟨lenL, lenR, Or.inl ⟨cuu, qe, by rw [stu, hs]⟩⟩,
      x26.trans a.twins, open_keep (memU _ (fun e => ?_)) a.room⟩, cuu, regsU, memU⟩
    have := congrArg BitVec.toNat e
    rw [addr_nat' (by omega), frame_nat (by omega) (by decide)] at this
    omega
  · rw [← hq] at qe
    refine Or.inr ⟨by rw [qe]; simp, ctxU, regsU, fun p _ _ h => memU p h,
      rep_keep24 wl (by omega) dl memU a.left, rep_keep24 wr (by omega) dr memU a.right,
      x26.trans a.twins, fun _ => ⟨p, q', qe, upc, u4, u17, u18, p1, p2,
        ⟨lenL, lenR, Or.inr ⟨t, partnerIdx t p + 1, hs, by rw [stu, st1], pi, ?_, q'e⟩⟩⟩,
      fun h => by simp at h⟩
    · have f2 := facts' (2 * P) (by omega)
      have f3 := facts' (partnerFrame P t) (by unfold partnerFrame; split <;> omega)
      rw [← tl, cap_top sl wl] at f2
      rw [cuu, slot_toNat (by omega)]
where facts' : ∀ i, i < 824 → (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by decide +kernel

#print axioms rep_keep24
#print axioms Ctx.keep24
#print axioms live_step

end Alias29.U2752.Top.Mem
