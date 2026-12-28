import Top2752ScanVisit
import Top2752ScanFuel

/-!
# The fill loop at a join

Status: proves that the shared HT3 code simulates `fillP` at a join (or the root) whose children
are simulated by `Visit`; not shown: `Visit` itself (`Top2752ScanNext`, by induction on `Shape`).

Definitions.
* `Kids P sl sr`: join `P` (`1 ≤ P < 412`) has well-formed children `sl`, `sr` at `2P`, `2P + 1`,
  with disjoint nodes not containing `P`.
* `fillUnit sl sr V` = `40 + 4·(sl.cap + sr.cap) + V`: the steps of one draw.

Statement (`fill_run`). With `Kids P sl sr`, `Visit` for both children within `V` steps, and `At`
for the `Half` `x` with `room sl sr x ≤ f`, the machine simulates
`fillP P (nextP T sl) (nextP T sr) (f + 1) x` within `(f + 3)·fillUnit sl sr V` steps and leaves
`FillOut`.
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

def fillUnit (sl sr : Shape) (V : Nat) : Nat := 40 + 4 * (sl.cap + sr.cap) + V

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

/-- The claim for the drawing steps at fuel `f + 1`. -/
def IdleClaim (im : Image) (base : Word) (T : Leaves) (P : Nat) (sl sr : Shape) (U f : Nat) : Prop :=
  ∀ (s : MachineState) (x : Half) (E : Bool), At base T P sl sr E s x → curOf s P = 0 →
    room sl sr x ≤ f →
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x) ((f + 2) * U)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c)

/-- From `resume` after the drawing child grew: the scan, then either the hit or the next
draw. -/
theorem draw_cont (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape} {V : Nat}
    (k : Kids P sl sr) {f : Nat} (ih : ∀ f', f = f' + 1 → IdleClaim im base T P sl sr (fillUnit sl sr V) f')
    {t : MachineState} {x : Half} {E : Bool} (pc : t.pc = loc base 18)
    (p4 : t.getReg .x4 = addr (2 * P + stepOf t P % 2)) (ctx : Ctx t T)
    (rl : Rep t sl x.l) (rr : Rep t sr x.r)
    (tw : t.getReg .x26 = twinWord (x.l.twins || x.r.twins || E)) (o : Open t P)
    (st : x.s = stepOf t P + 1)
    (lenL : x.l.es.length = (x.s + 1) / 2) (lenR : x.r.es.length = x.s / 2)
    (hq : x.q = newP P x.l.es x.r.es (stepOf t P)) (hr : room sl sr x + 1 ≤ f) :
    SimRun im t (fillP P (nextP T sl) (nextP T sr) f x)
      (21 + 4 * (sl.cap + sr.cap) + (f + 1) * fillUnit sl sr V)
      (fun w y c => FillOut base T P sl sr E t w y ∧ Fair c) := by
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
  have e2 : (f' + 1 + 1) * fillUnit sl sr V = (f' + 2) * fillUnit sl sr V := rfl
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
    refine (SimRun.steps_then run rest).conseq (by rw [e2]; omega) ?_
    rintro u y cost ⟨c', ⟨h, fc⟩, -, e⟩ -
    exact ⟨FillOut.trans regsW (fun p _ _ hp => memW p hp) h, by rw [e]; exact (fair_steps run).add fc⟩
  · -- a hit: the loop returns
    rw [fillP_step, if_pos (by rw [qe]; rfl)]
    refine (SimRun.steps_then run (SimRun.of_steps_val (true, x) (Steps.refl w))).conseq
      (by rw [e2]; omega) ?_
    rintro u y cost ⟨c', ⟨rfl, rfl, e1⟩, -, e⟩ -
    refine ⟨⟨ctxW, regsW, fun p _ _ hp => memW p hp, rlW, rrW, x26.trans tw,
      fun _ => ⟨p, q', qe, upc, w4, u17, u18, p1, p2,
        ⟨lenL, lenR, Or.inr ⟨(stepOf t P), partnerIdx (stepOf t P) p + 1, st, by rw [stu]; unfold stepOf half; rw [m1], pi, ?_,
          by rw [q'e, hq]⟩⟩⟩,
      fun h => by simp at h⟩, by rw [e, e1]; exact (fair_steps run).add (fair_zero)⟩
    have f2 := big (2 * P) (by have := k.hi; omega)
    have f3 := big (partnerFrame P (stepOf t P)) (by have := k.hi; unfold partnerFrame; split <;> omega)
    rw [← k.tl, cap_top sl k.wl] at f2
    obtain ⟨-, f2⟩ := f2
    obtain ⟨-, f3⟩ := f3
    rw [cuu, slot_toNat (by omega)]

/-! ### One draw, and the loop -/

theorem idle_step (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape} {V : Nat}
    (k : Kids P sl sr) (vl : Visit im base T sl V) (vr : Visit im base T sr V) (f : Nat)
    (ih : ∀ f', f = f' + 1 → IdleClaim im base T P sl sr (fillUnit sl sr V) f') :
    IdleClaim im base T P sl sr (fillUnit sl sr V) f := by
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
  set U := fillUnit sl sr V with hU
  have eU : (f + 2) * U = (f + 1) * U + U := by ring
  unfold fillUnit at hU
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
    refine (SimRun.steps_then run01 (SimRun.bind run
      (P₂ := fun _ _ _ w y c => FillOut base T P sl sr E s w y ∧ Fair c)
      (m₂ := 21 + 4 * (sl.cap + sr.cap) + (f + 1) * U) ?_)).conseq (by omega) ?_
    · rintro t y c₁ ⟨h, -⟩ _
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
        refine (draw_cont c k ih (x := ⟨y.2, x.r, x.s + 1, newP P y.2.es x.r.es x.s⟩) (E := E)
          (h.done hy).1 (by rw [(h.done hy).2, k.tl, stT, ev, Nat.add_zero]) h.ctx h.rep rrT
          (by rw [h.twins, tw_l]) (open_keep aT a.room) (by rw [stT])
          (by dsimp only; omega) (by dsimp only; omega) (by rw [stT])
          (by unfold room at hr ⊢; dsimp only; omega)).conseq le_rfl ?_
        rintro w z _ ⟨hz, fz⟩ _
        exact ⟨FillOut.trans regsT memT hz, fz⟩
      · have hy' : y.1 = false := Bool.eq_false_iff.mpr hy
        rw [if_neg hy]
        rw [if_neg hy] at len
        refine (SimRun.of_steps_val _ (Steps.refl t)).conseq (Nat.zero_le _) ?_
        rintro w z cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_, fair_zero⟩
        exact ⟨h.ctx, regsT, memT, h.rep, rrT, by rw [h.twins, tw_l], fun h' => by simp at h',
          fun _ => ⟨h.fail hy', ⟨by dsimp only; rw [len]; exact lenL, lenR, Or.inl ⟨cuT, q0, stT⟩⟩, q0⟩⟩
    · rintro w y cost ⟨c', ⟨t, a', c₁, c₂, ⟨-, f1⟩, -, ⟨h3, f2⟩, -, e2⟩, -, e1⟩ -
      exact ⟨h3, by rw [e1, e2]; exact (fair_steps run01).add (f1.add f2)⟩
  · rw [if_neg ev]
    have od : x.s % 2 = 1 := by omega
    rw [od] at u14
    have run := vr u1 x.r (x.l.twins || E) pc1 (by rw [u14, k.tr]) ctx1
      (Rep.congr sr x.r (fun p _ => m1 p) a.right) (by rw [x26_1, a.twins, tw_r])
    refine (SimRun.steps_then run01 (SimRun.bind run
      (P₂ := fun _ _ _ w y c => FillOut base T P sl sr E s w y ∧ Fair c)
      (m₂ := 21 + 4 * (sl.cap + sr.cap) + (f + 1) * U) ?_)).conseq (by omega) ?_
    · rintro t y c₁ ⟨h, -⟩ _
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
        refine (draw_cont c k ih (x := ⟨x.l, y.2, x.s + 1, newP P x.l.es y.2.es x.s⟩) (E := E)
          (h.done hy).1 (by rw [(h.done hy).2, k.tr, stT, od]) h.ctx rlT h.rep
          (by rw [h.twins, tw_r]) (open_keep aT a.room) (by rw [stT])
          (by dsimp only; omega) (by dsimp only; omega) (by rw [stT])
          (by unfold room at hr ⊢; dsimp only; omega)).conseq le_rfl ?_
        rintro w z _ ⟨hz, fz⟩ _
        exact ⟨FillOut.trans regsT memT hz, fz⟩
      · have hy' : y.1 = false := Bool.eq_false_iff.mpr hy
        rw [if_neg hy]
        rw [if_neg hy] at len
        refine (SimRun.of_steps_val _ (Steps.refl t)).conseq (Nat.zero_le _) ?_
        rintro w z cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨?_, fair_zero⟩
        exact ⟨h.ctx, regsT, memT, rlT, h.rep, by rw [h.twins, tw_r], fun h' => by simp at h',
          fun _ => ⟨h.fail hy', ⟨lenL, by dsimp only; rw [len]; exact lenR, Or.inl ⟨cuT, q0, stT⟩⟩, q0⟩⟩
    · rintro w y cost ⟨c', ⟨t, a', c₁, c₂, ⟨-, f1⟩, -, ⟨h3, f2⟩, -, e2⟩, -, e1⟩ -
      exact ⟨h3, by rw [e1, e2]; exact (fair_steps run01).add (f1.add f2)⟩

theorem idle_fill (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape} {V : Nat}
    (k : Kids P sl sr) (vl : Visit im base T sl V) (vr : Visit im base T sr V) :
    ∀ f, IdleClaim im base T P sl sr (fillUnit sl sr V) f := by
  intro f
  induction f with
  | zero => exact idle_step c k vl vr 0 (fun f' h => absurd h (by omega))
  | succ f ih => exact idle_step c k vl vr (f + 1) (fun f' h => by
      obtain rfl : f = f' := by omega
      exact ih)

theorem fill_run (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape} {V : Nat}
    (k : Kids P sl sr) (vl : Visit im base T sl V) (vr : Visit im base T sr V) {f : Nat}
    {s : MachineState} {x : Half} {E : Bool} (a : At base T P sl sr E s x) (hr : room sl sr x ≤ f) :
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x) ((f + 3) * fillUnit sl sr V)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c) := by
  have eU : (f + 3) * fillUnit sl sr V = (f + 2) * fillUnit sl sr V + fillUnit sl sr V := by ring
  have hU : fillUnit sl sr V = 40 + 4 * (sl.cap + sr.cap) + V := rfl
  by_cases live : curOf s P = 0
  · exact (idle_fill c k vl vr f s x E a live hr).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨u, n, run, hn, res⟩ := live_step c k.lo k.hi k.wl k.wr k.tl k.tr k.dl k.dr a live
    rcases res with ⟨-, a', cu, regs, mem⟩ | ⟨qne, fo⟩
    · refine (SimRun.steps_then run (idle_fill c k vl vr f u x E a' cu hr)).conseq (by omega) ?_
      rintro t y cost ⟨c', ⟨h, fc⟩, -, e⟩ -
      exact ⟨FillOut.trans regs (fun p _ _ hp => mem p hp) h, by rw [e]; exact (fair_steps run).add fc⟩
    · rw [fillP_step, if_pos (by cases hq : x.q with
        | nil => exact absurd hq qne
        | cons _ _ => rfl)]
      refine (SimRun.steps_then run (SimRun.of_steps_val (true, x) (Steps.refl u))).conseq
        (by omega) ?_
      rintro t y cost ⟨c', ⟨rfl, rfl, e1⟩, -, e⟩ -
      exact ⟨fo, by rw [e, e1]; exact (fair_steps run).add (fair_zero)⟩

#print axioms draw_cont
#print axioms idle_fill
#print axioms fill_run

end Alias29.U2752.Top.Mem
