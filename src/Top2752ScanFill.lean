import Top2752ScanVisit
import Top2752ScanBind
import Top2752ScanFuelPrice

/-!
# The fill loop at a join

The entry price is the remaining work of the children, one draw per
unfilled child slot and one final draw. A live cursor uses one more
draw. The model recursion index `f` still bounds `room`, independently of
the machine fuel. Each successful return restores the zero-cursor price
of the new half, even when the cursor remains live.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

private theorem big : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

structure Kids (P : Nat) (sl sr : Shape) : Prop where
  lo : 1 ≤ P
  hi : P < 412
  wl : Wf sl
  wr : Wf sr
  tl : sl.top = 2 * P
  tr : sr.top = 2 * P + 1
  dl : P ∉ sl.nodes
  dr : P ∉ sr.nodes
  dlr : ∀ i ∈ sl.nodes, i ∉ sr.nodes

theorem Kids.drl {P : Nat} {sl sr : Shape} (k : Kids P sl sr) : ∀ i ∈ sr.nodes, i ∉ sl.nodes :=
  fun i hr hl => k.dlr i hl hr

theorem tw_l (a b e : Bool) : twinWord (a || (b || e)) = twinWord (a || b || e) := by
  cases a <;> cases b <;> cases e <;> rfl

theorem tw_r (a b e : Bool) : twinWord (a || (b || e)) = twinWord (b || a || e) := by
  cases a <;> cases b <;> cases e <;> rfl

theorem untouched {S : Shape} (w : Wf S) {P : Nat} (h1 : 1 ≤ P) (hP : P < 824) (d : P ∉ S.nodes) (off : Nat)
    (ho : off = 0 ∨ off = 24) : ¬ Touch S (frameAt P off) := by
  have own : Own P 0 (frameAt P off) := by rcases ho with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  rintro (b | ⟨i, hi, a⟩)
  · exact (own_area hP (show 0 < 824 by decide) (by omega) (Nat.zero_le _) own).2 b
  · exact (own_area hP (wf_nodes S w i hi).2 (fun e => d (e ▸ hi)) (Nat.zero_le _) own).1 a

theorem untouched0 {S : Shape} (w : Wf S) {P : Nat} (h1 : 1 ≤ P) (hP : P < 824)
    (d : P ∉ S.nodes) : ¬ Touch S (addr P) := by
  have := untouched w h1 hP d 0 (Or.inl rfl)
  simpa [frameAt] using this

theorem filter_zero (t : Nat) (L : List (Nat × Nat)) :
    L.filter (fun p => decide (0 ≤ partnerIdx t p)) = L :=
  List.filter_eq_self.mpr (fun _ _ => by simp)

theorem cur_idle {m : MachineState} {P : Nat} {x : Half} (hP : P < 412) (c0 : curOf m P = 0)
    (h : Cursor m P x.l x.r x.s x.q) : x.q = [] ∧ stepOf m P = x.s := by
  obtain ⟨-, -, h⟩ := h
  rcases h with ⟨-, q0, s0⟩ | ⟨t, k, -, -, -, hc, -⟩
  · exact ⟨q0, s0⟩
  · have := big (partnerFrame P t) (by unfold partnerFrame; split <;> omega)
    omega

variable {im : Image} {base : Word}

/-! ### After a child grew -/

/-- A failed draw terminates the pass. A hit must leave the price of the
new state available to its caller. Blocks count even on failure. -/
def Credit (v q : Nat) (hit : Bool) (v' q' : Nat) (c : ExecCost) : Prop :=
  c.blocks ≤ q ∧ (hit = true → c.steps + v' ≤ v ∧ c.blocks + q' ≤ q)

theorem Credit.prepend {v q v' q' V Q : Nat} {hit : Bool} {a b : ExecCost}
    (h : Credit v q hit v' q' b) (s : a.steps + v ≤ V) (k : a.blocks + q ≤ Q) :
    Credit V Q hit v' q' (a.add b) := by
  obtain ⟨hb, hr⟩ := h
  refine ⟨by simp only [ExecCost.add]; omega, fun ok => ?_⟩
  obtain ⟨hs, hk⟩ := hr ok
  simp only [ExecCost.add]
  omega

def PricedVisit (im : Image) (base : Word) (T : Leaves) (S : Shape) : Prop :=
  ∀ (s : MachineState) (st : St) (E : Bool), s.pc = base → s.getReg .x4 = addr S.top →
    Ctx s T → Rep s S st → s.getReg .x26 = twinWord (st.twins || E) →
    SimRun im s (nextP T S st) (fuelV S st) (fun t r c =>
      VisitOut base T S st E s t r ∧ Fair c ∧
      Credit (fuelV S st) (fuelQ S st) r.1 (fuelV S r.2) (fuelQ S r.2) c)

theorem idleV_min (l r : Shape) (x : Half) :
    fuelV l x.l + fuelV r x.r + drawPrice l r ≤ idleV l r x := by
  unfold idleV
  rw [Nat.succ_mul]
  omega

/-- One fewer available child slot pays for the descent, resume and partner scan. -/
theorem idleV_drop {l r : Shape} {x y : Half} {a : Nat}
    (roomEq : room l r y + 1 = room l r x)
    (child : a + (fuelV l y.l + fuelV r y.r) ≤ fuelV l x.l + fuelV r x.r) :
    a + (21 + 4 * (l.cap + r.cap) + idleV l r y) ≤ idleV l r x - 18 := by
  have price : drawPrice l r = 40 + 4 * (l.cap + r.cap) := rfl
  unfold idleV
  rw [roomEq, Nat.succ_mul (room l r x)]
  omega

/-- The claim for the drawing steps at fuel `f + 1`. -/
def IdleClaim (im : Image) (base : Word) (T : Leaves) (P : Nat) (sl sr : Shape) (f : Nat) : Prop :=
  ∀ (s : MachineState) (x : Half) (E : Bool), At base T P sl sr E s x → curOf s P = 0 →
    room sl sr x ≤ f →
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x) (idleV sl sr x)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c ∧
        Credit (idleV sl sr x) (idleQ sl sr x) y.1 (idleV sl sr y.2) (idleQ sl sr y.2) c)

/-- From `resume` after the drawing child grew: the scan, then either the hit or the next
draw. -/
theorem draw_cont (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) {f : Nat} (ih : ∀ f', f = f' + 1 → IdleClaim im base T P sl sr f')
    {t : MachineState} {x : Half} {E : Bool} (pc : t.pc = loc base 18)
    (p4 : t.getReg .x4 = addr (2 * P + stepOf t P % 2)) (ctx : Ctx t T)
    (rl : Rep t sl x.l) (rr : Rep t sr x.r)
    (tw : t.getReg .x26 = twinWord (x.l.twins || x.r.twins || E)) (o : Open t P)
    (st : x.s = stepOf t P + 1)
    (lenL : x.l.es.length = (x.s + 1) / 2) (lenR : x.r.es.length = x.s / 2)
    (hq : x.q = newP P x.l.es x.r.es (stepOf t P)) (hr : room sl sr x + 1 ≤ f) :
    SimRun im t (fillP P (nextP T sl) (nextP T sr) f x)
      (21 + 4 * (sl.cap + sr.cap) + idleV sl sr x)
      (fun w y c => FillOut base T P sl sr E t w y ∧ Fair c ∧
        Credit (21 + 4 * (sl.cap + sr.cap) + idleV sl sr x) (idleQ sl sr x)
          y.1 (idleV sl sr y.2) (idleQ sl sr y.2) c) := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have klo := k.lo
  have khi := k.hi
  have t2 := Nat.mod_lt (stepOf t P) (show 0 < 2 by decide)
  have oS : startOf t (partnerFrame P (stepOf t P)) = (lists (partnerFrame P (stepOf t P))).toNat := by
    unfold partnerFrame
    split
    · obtain ⟨_, n⟩ := rep_node sr x.r rr; rw [k.tr] at n; exact n.start
    · obtain ⟨_, n⟩ := rep_node sl x.l rl; rw [k.tl] at n; exact n.start
  obtain ⟨v, run1, pc1, kp1, hv⟩ := resume_have c pc k.lo k.hi p4 ctx.mode
    (ctx.statics _ (by omega) (by omega)) oS
  have m1 := getMem_of_mem kp1.mem
  have rl1 : Rep v sl x.l := Rep.congr sl x.l (fun p _ => m1 p) rl
  have rr1 : Rep v sr x.r := Rep.congr sr x.r (fun p _ => m1 p) rr
  obtain ⟨lX, nX⟩ := rep_node sl x.l rl1
  obtain ⟨lY, nY⟩ := rep_node sr x.r rr1
  rw [k.tl] at nX
  rw [k.tr] at nY
  obtain ⟨w, n, run2, hn, w4, regs2, mem2, res⟩ := partner_step c pc1 k.lo k.hi hv nX nY
    (by rw [← k.tl, cap_top sl k.wl]) (by rw [← k.tr, cap_top sr k.wr])
    (by rw [lenL, st]; omega) (by rw [lenR, st]) (Nat.zero_le _)
  have bX := nX.bound
  rw [lenL, st] at bX
  have kl : partners (stepOf t P) ≤ sl.cap := by unfold partners; omega
  have hn' : n ≤ 15 + 4 * (sl.cap + sr.cap) := by omega
  have sv : ∀ r ∈ TopSeek.scratch, r ∈ visitRegs := fun r h => by
    simp only [visitRegs, List.mem_append]; exact Or.inr h
  have regsW : RegsPreserved visitRegs t w := kp1.regs.trans regs2 sv sv
  have memW (p : Word) (hp : p ≠ frameAt P 24) : w.getMem p = t.getMem p := (mem2 p hp).trans (m1 p)
  have ctxW : Ctx w T := Ctx.keep24 (by have := k.hi; omega) ctx regsW memW
  have x26 : w.getReg .x26 = t.getReg .x26 :=
    (regs2 .x26 (by decide)).trans (kp1.regs .x26 (by decide))
  have rlW := rep_keep24 k.wl (by have := k.hi; omega) k.dl memW rl
  have rrW := rep_keep24 k.wr (by have := k.hi; omega) k.dr memW rr
  have run : Steps im t (6 + n) (6 + n) w := run1.trans run2
  rw [filter_zero, ← hq] at res
  rcases res with ⟨qe, upc, stu, cuu⟩ | ⟨p, q', qe, p1, p2, pi, upc, stu, cuu, u17, u18, q'e⟩
  · -- empty: the next draw
    have a : At base T P sl sr E w x :=
      ⟨upc, w4, ctxW, rlW, rrW, ⟨lenL, lenR, Or.inl ⟨cuu, qe, by rw [stu, st]⟩⟩,
        x26.trans tw, open_keep (memW _ (fun e => by
          have := congrArg BitVec.toNat e
          rw [addr_nat' (by have := k.hi; omega), frame_nat (by have := k.hi; omega) (by decide)] at this
          omega)) o⟩
    have rest := ih f' rfl w x E a cuu (by omega)
    refine (SimRun.steps_then run rest).conseq (by omega) ?_
    rintro u y cost ⟨c', ⟨h, fc, hc⟩, -, e⟩ -
    exact ⟨FillOut.trans regsW (fun p _ _ hp => memW p hp) h, by rw [e]; exact (fair_steps run).add fc,
      by rw [e]; exact hc.prepend (by dsimp only; omega) (by dsimp only; omega)⟩
  · -- a hit: the loop returns
    rw [fillP_step, if_pos (by rw [qe]; rfl)]
    refine (SimRun.steps_then run (SimRun.of_steps_val (true, x) (Steps.refl w))).conseq
      (by omega) ?_
    rintro u y cost ⟨c', ⟨rfl, rfl, e1⟩, -, e⟩ -
    refine ⟨⟨ctxW, regsW, fun p _ _ hp => memW p hp, rlW, rrW, x26.trans tw,
      fun _ => ⟨p, q', qe, upc, w4, u17, u18, p1, p2,
        ⟨lenL, lenR, Or.inr ⟨(stepOf t P), partnerIdx (stepOf t P) p + 1, st, by rw [stu]; unfold stepOf half; rw [m1], pi, ?_,
          by rw [q'e, hq]⟩⟩⟩,
      fun h => by simp at h⟩, by rw [e, e1]; exact (fair_steps run).add fair_zero,
      by rw [e, e1]; unfold Credit; simp only [ExecCost.add]; omega⟩
    have f2 := big (2 * P) (by have := k.hi; omega)
    have f3 := big (partnerFrame P (stepOf t P)) (by have := k.hi; unfold partnerFrame; split <;> omega)
    rw [← k.tl, cap_top sl k.wl] at f2
    obtain ⟨-, f2⟩ := f2
    obtain ⟨-, f3⟩ := f3
    rw [cuu, slot_toNat (by omega)]

/-! ### One draw, and the loop -/

theorem idle_step (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) (vl : PricedVisit im base T sl) (vr : PricedVisit im base T sr) (f : Nat)
    (ih : ∀ f', f = f' + 1 → IdleClaim im base T P sl sr f') :
    IdleClaim im base T P sl sr f := by
  intro s x E a c0 hr
  have klo := k.lo
  have khi := k.hi
  obtain ⟨q0, st0⟩ := cur_idle k.hi c0 a.cursor
  obtain ⟨lenL, lenR, -⟩ := a.cursor
  rw [fillP_step, if_neg (by rw [q0]; decide)]
  obtain ⟨u0, k0, run0, hk0, pc0, u04, kp0⟩ := seek_at c a.pc k.hi a.frame a.ctx a.room
  have m0 := getMem_of_mem kp0.mem
  have stu0 : stepOf u0 P = x.s := by rw [stepOf, half, m0]; exact st0
  have cu0 : curOf u0 P = 0 := by rw [curOf, half, m0]; exact c0
  obtain ⟨u1, run1, pc1, u14, kp1⟩ := join_draw c pc0 k.hi u04
    (static_congr (fun _ _ => m0 _) (a.ctx.statics P k.lo (by omega))) cu0
    ((kp0.regs .x7 (by decide)).trans a.ctx.mode) (half_lt _ _ _)
  have m1 (p : Word) : u1.getMem p = s.getMem p := (getMem_of_mem kp1.mem p).trans (m0 p)
  have sv : ∀ r ∈ TopSeek.scratch, r ∈ visitRegs := fun r h => by
    simp only [visitRegs, List.mem_append]; exact Or.inr h
  have regs1 : RegsPreserved visitRegs s u1 := kp0.regs.trans kp1.regs sv sv
  have ctx1 : Ctx u1 T := Ctx.keep24 (P := P) (by omega) a.ctx regs1 (fun p _ => m1 p)
  have x26_1 : u1.getReg .x26 = s.getReg .x26 :=
    (kp1.regs .x26 (by decide)).trans (kp0.regs .x26 (by decide))
  rw [stu0] at u14
  have run01 := run0.trans run1
  have hV := idleV_min sl sr x
  unfold drawPrice at hV
  -- the frame words of `P` after a child visit
  have keepP {S : Shape} (w : Wf S) (d : P ∉ S.nodes) {t : MachineState}
      (mem : ∀ p, ¬ Touch S p → t.getMem p = u1.getMem p) :
      stepOf t P = x.s ∧ curOf t P = 0 ∧ t.getMem (addr P) = s.getMem (addr P) := by
    have e24 := (mem _ (untouched w k.lo (by omega) d 24 (Or.inr rfl))).trans (m1 _)
    refine ⟨by rw [stepOf, half, e24]; exact st0, by rw [curOf, half, e24]; exact c0,
      (mem _ (untouched0 w k.lo (by omega) d)).trans (m1 _)⟩
  by_cases ev : x.s % 2 = 0
  · rw [if_pos ev]
    rw [ev, Nat.add_zero] at u14
    have run := vl u1 x.l (x.r.twins || E) pc1 (by rw [u14, k.tl]) ctx1
      (Rep.congr sl x.l (fun p _ => m1 p) a.left) (by rw [x26_1, a.twins, tw_l])
    refine (SimRun.steps_then run01 (SimRun.bind_remaining run (M := idleV sl sr x - 18)
      (P₂ := fun _ _ c₁ w y c₂ => FillOut base T P sl sr E s w y ∧ Fair c₂ ∧
        Credit (idleV sl sr x - 18) (idleQ sl sr x) y.1
          (idleV sl sr y.2) (idleQ sl sr y.2) (c₁.add c₂))
      (by omega) ?_)).conseq (by omega) ?_
    · rintro t y c₁ ⟨h, _, bnd, keep⟩ _
      obtain ⟨stT, cuT, aT⟩ := keepP k.wl k.dl h.mem
      have regsT : RegsPreserved visitRegs s t := regs1.trans h.regs (fun _ h => h) (fun _ h => h)
      have memT : ∀ p, ¬ Touch sl p → ¬ Touch sr p → p ≠ frameAt P 24 → t.getMem p = s.getMem p :=
        fun p a _ _ => (h.mem p a).trans (m1 p)
      have rrT : Rep t sr x.r := rep_keep k.wl k.wr k.drl h.mem
        (Rep.congr sr x.r (fun p _ => m1 p) a.right)
      have len := h.len
      by_cases hy : y.1 = true
      · rw [if_pos hy]
        rw [if_pos hy] at len
        obtain ⟨_, nl⟩ := rep_node sl y.2 h.rep
        have bl := nl.bound
        let next : Half := ⟨y.2, x.r, x.s + 1, newP P y.2.es x.r.es x.s⟩
        obtain ⟨spent, blocks⟩ := keep hy
        have drop : room sl sr next + 1 = room sl sr x := by
          unfold room; dsimp only [next]; omega
        have pay := idleV_drop (a := c₁.steps) drop (by dsimp only [next]; omega)
        refine (draw_cont c k ih (x := next) (E := E)
          (h.done hy).1 (by rw [(h.done hy).2, k.tl, stT, ev, Nat.add_zero]) h.ctx h.rep rrT
          (by rw [h.twins, tw_l]) (open_keep aT a.room) (by rw [stT])
          (by dsimp only [next]; omega) (by dsimp only [next]; omega) (by rw [stT])
          (by omega)).conseq (by omega) ?_
        rintro w z _ ⟨hz, fz, credit⟩ _
        exact ⟨FillOut.trans regsT memT hz, fz, credit.prepend pay
          (by dsimp only [idleQ, next]; omega)⟩
      · have hy' : y.1 = false := Bool.eq_false_iff.mpr hy
        rw [if_neg hy]
        rw [if_neg hy] at len
        refine (SimRun.of_steps_val _ (Steps.refl t)).conseq (Nat.zero_le _) ?_
        rintro w z cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_, fair_zero, by
          exact ⟨by dsimp only [ExecCost.add, idleQ]; omega, fun h => by cases h⟩⟩
        exact ⟨h.ctx, regsT, memT, h.rep, rrT, by rw [h.twins, tw_l], fun h' => by simp at h',
          fun _ => ⟨h.fail hy', ⟨by dsimp only; rw [len]; exact lenL, lenR, Or.inl ⟨cuT, q0, stT⟩⟩, q0⟩⟩
    · rintro w y cost ⟨c', ⟨t, a', c₁, c₂, ⟨-, f1, -⟩, -, ⟨h3, f2, credit⟩, -, e2⟩, -, e1⟩ -
      rw [e1, e2]
      exact ⟨h3, (fair_steps run01).add (f1.add f2),
        credit.prepend (by dsimp only; omega) (by dsimp only; omega)⟩
  · rw [if_neg ev]
    have od : x.s % 2 = 1 := by omega
    rw [od] at u14
    have run := vr u1 x.r (x.l.twins || E) pc1 (by rw [u14, k.tr]) ctx1
      (Rep.congr sr x.r (fun p _ => m1 p) a.right) (by rw [x26_1, a.twins, tw_r])
    refine (SimRun.steps_then run01 (SimRun.bind_remaining run (M := idleV sl sr x - 18)
      (P₂ := fun _ _ c₁ w y c₂ => FillOut base T P sl sr E s w y ∧ Fair c₂ ∧
        Credit (idleV sl sr x - 18) (idleQ sl sr x) y.1
          (idleV sl sr y.2) (idleQ sl sr y.2) (c₁.add c₂))
      (by omega) ?_)).conseq (by omega) ?_
    · rintro t y c₁ ⟨h, _, bnd, keep⟩ _
      obtain ⟨stT, cuT, aT⟩ := keepP k.wr k.dr h.mem
      have regsT : RegsPreserved visitRegs s t := regs1.trans h.regs (fun _ h => h) (fun _ h => h)
      have memT : ∀ p, ¬ Touch sl p → ¬ Touch sr p → p ≠ frameAt P 24 → t.getMem p = s.getMem p :=
        fun p _ b _ => (h.mem p b).trans (m1 p)
      have rlT : Rep t sl x.l := rep_keep k.wr k.wl k.dlr h.mem
        (Rep.congr sl x.l (fun p _ => m1 p) a.left)
      have len := h.len
      by_cases hy : y.1 = true
      · rw [if_pos hy]
        rw [if_pos hy] at len
        obtain ⟨_, nr⟩ := rep_node sr y.2 h.rep
        have br := nr.bound
        let next : Half := ⟨x.l, y.2, x.s + 1, newP P x.l.es y.2.es x.s⟩
        obtain ⟨spent, blocks⟩ := keep hy
        have drop : room sl sr next + 1 = room sl sr x := by
          unfold room; dsimp only [next]; omega
        have pay := idleV_drop (a := c₁.steps) drop (by dsimp only [next]; omega)
        refine (draw_cont c k ih (x := next) (E := E)
          (h.done hy).1 (by rw [(h.done hy).2, k.tr, stT, od]) h.ctx rlT h.rep
          (by rw [h.twins, tw_r]) (open_keep aT a.room) (by rw [stT])
          (by dsimp only [next]; omega) (by dsimp only [next]; omega) (by rw [stT])
          (by omega)).conseq (by omega) ?_
        rintro w z _ ⟨hz, fz, credit⟩ _
        exact ⟨FillOut.trans regsT memT hz, fz, credit.prepend pay
          (by dsimp only [idleQ, next]; omega)⟩
      · have hy' : y.1 = false := Bool.eq_false_iff.mpr hy
        rw [if_neg hy]
        rw [if_neg hy] at len
        refine (SimRun.of_steps_val _ (Steps.refl t)).conseq (Nat.zero_le _) ?_
        rintro w z cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_, fair_zero, by
          exact ⟨by dsimp only [ExecCost.add, idleQ]; omega, fun h => by cases h⟩⟩
        exact ⟨h.ctx, regsT, memT, rlT, h.rep, by rw [h.twins, tw_r], fun h' => by simp at h',
          fun _ => ⟨h.fail hy', ⟨lenL, by dsimp only; rw [len]; exact lenR, Or.inl ⟨cuT, q0, stT⟩⟩, q0⟩⟩
    · rintro w y cost ⟨c', ⟨t, a', c₁, c₂, ⟨-, f1, -⟩, -, ⟨h3, f2, credit⟩, -, e2⟩, -, e1⟩ -
      rw [e1, e2]
      exact ⟨h3, (fair_steps run01).add (f1.add f2),
        credit.prepend (by dsimp only; omega) (by dsimp only; omega)⟩

theorem idle_fill (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) (vl : PricedVisit im base T sl) (vr : PricedVisit im base T sr) :
    ∀ f, IdleClaim im base T P sl sr f := by
  intro f
  induction f with
  | zero => exact idle_step c k vl vr 0 (fun f' h => absurd h (by omega))
  | succ f ih => exact idle_step c k vl vr (f + 1) (fun f' h => by
      obtain rfl : f = f' := by omega
      exact ih)

theorem fill_run (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) (vl : PricedVisit im base T sl) (vr : PricedVisit im base T sr) {f : Nat}
    {s : MachineState} {x : Half} {E : Bool} (a : At base T P sl sr E s x) (hr : room sl sr x ≤ f) :
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x)
      (idleV sl sr x + drawPrice sl sr)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c ∧
        Credit (idleV sl sr x + drawPrice sl sr) (idleQ sl sr x) y.1
          (idleV sl sr y.2) (idleQ sl sr y.2) c) := by
  have hU : drawPrice sl sr = 40 + 4 * (sl.cap + sr.cap) := rfl
  by_cases live : curOf s P = 0
  · refine (idle_fill c k vl vr f s x E a live hr).conseq (by omega) ?_
    rintro _ y cost ⟨h, fc, hb, hc⟩ -
    refine ⟨h, fc, hb, fun ok => ?_⟩
    obtain ⟨st, bl⟩ := hc ok
    exact ⟨by omega, bl⟩
  · obtain ⟨u, n, run, hn, res⟩ := live_step c k.lo k.hi k.wl k.wr k.tl k.tr k.dl k.dr a live
    rcases res with ⟨-, a', cu, regs, mem⟩ | ⟨qne, fo⟩
    · refine (SimRun.steps_then run (idle_fill c k vl vr f u x E a' cu hr)).conseq (by omega) ?_
      rintro t y cost ⟨c', ⟨h, fc, hc⟩, -, e⟩ -
      exact ⟨FillOut.trans regs (fun p _ _ hp => mem p hp) h, by rw [e]; exact (fair_steps run).add fc,
        by rw [e]; exact hc.prepend (by dsimp only; omega) (by dsimp only; omega)⟩
    · rw [fillP_step, if_pos (by cases hq : x.q with
        | nil => exact absurd hq qne
        | cons _ _ => rfl)]
      refine (SimRun.steps_then run (SimRun.of_steps_val (true, x) (Steps.refl u))).conseq
        (by omega) ?_
      rintro t y cost ⟨c', ⟨rfl, rfl, e1⟩, -, e⟩ -
      exact ⟨fo, by rw [e, e1]; exact (fair_steps run).add fair_zero,
        by rw [e, e1]; unfold Credit; simp only [ExecCost.add]; omega⟩

#print axioms draw_cont
#print axioms idle_fill
#print axioms fill_run

end Alias29.U2752.Top.Mem
