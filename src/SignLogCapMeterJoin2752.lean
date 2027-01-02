import SignLogCapMeterLoop2752
import Top2752ScanJoinBatch
import SignLogCapMeterUse2752

namespace Alias29.U2752.Top.Mem.Meter
open Alias29.Images
set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Frames (addr lists capacity)
variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {K : Ch}
  {s : MachineState} {es : List Ent} {sm : Nat} {q : List (Nat × Nat)}


private theorem resume_w (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (room : es.length < capAt P) {t k f : Nat}
    (st : stepOf s P = t) (cur : curOf s P = (lists (partnerFrame P t)).toNat + 32 * k)
    (part : k ≤ partners t) (idx : k ≤ if t % 2 = 0 then K.Y.length else K.X.length)
    (draw : t < K.X.length + K.Y.length) (fuel : mu P K es (t + 1) ≤ f) :
    SimRun im s (runB P K f es (t + 1)
        ((newP P K.X K.Y t).filter fun p => decide (k ≤ partnerIdx t p)))
      (15 + (f + 1) * unitCost P K)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ ExactCost cost ∧
        es.length + cost.blocks = xs.length) := by
  obtain ⟨u, run₁, pc₁, frame, ku⟩ := seek_join c.scan pc lo hi p4 h.env.root
    (h.env.statics P (by omega) le_rfl (by omega)) h.node.finish room
  have mem₁ := getMem_of_mem ku.mem
  have hu := h.keep24 lo hi (RegsPreserved.ports (kept_visit ku) ports_visit) (fun p _ => mem₁ p)
  obtain ⟨st₁, cur₁⟩ := step_cur_eq (P := P) (mem₁ (frameAt P 24))
  have su := st₁.trans st
  obtain ⟨v, run₂, pc₂, kv, haveB⟩ := live_have_b c.scan pc₁ (by omega) hi frame
    ((ku.regs .x7 (by decide)).trans p7) (hu.env.statics P (by omega) le_rfl (by omega))
    (k := k) (by rw [su, cur₁, cur])
  rw [su] at haveB
  have mem₂ := getMem_of_mem kv.mem
  have hv := hu.keep24 lo hi (RegsPreserved.ports (kept_visit kv) ports_visit) (fun p _ => mem₂ p)
  have sv := (step_cur_eq (P := P) (mem₂ (frameAt P 24))).1.trans su
  have run := run₁.trans run₂
  have loop := claimHw_all c T K lo hi f v es t k pc₂ haveB hv sv part idx draw room fuel
  refine (SimRun.steps_then run loop).conseq le_rfl ?_
  rintro w xs cost ⟨cost', ⟨result, fair, blocks⟩, -, rfl⟩ -
  refine ⟨result.pre ?_ (fun p _ _ => (mem₂ p).trans (mem₁ p)), (straight run).add fair, ?_⟩
  · exact fun r hr => ((kept_visit kv) r hr).trans ((kept_visit ku) r hr)
  · simpa only [ExecCost.add, Nat.zero_add] using blocks

theorem complete_w (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (cursor : CursorB s P K.X K.Y sm q)
    (draws : sm ≤ K.X.length + K.Y.length) (f : Nat) (fuel : mu P K es sm ≤ f) :
    SimRun im s (runB P K f es sm q) ((f + 1) * unitCost P K + 100)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ ExactCost cost ∧
        es.length + cost.blocks = xs.length) := by
  have base : 15 ≤ unitCost P K := by unfold unitCost; omega
  by_cases full : capAt P ≤ es.length
  · rw [runB, moreB_full f full]
    exact (full_exit_w c lo hi pc p4 p7 h full).conseq
      (by omega)
      (fun _ _ _ result _ => result)
  rcases cursor with ⟨zero, rfl, step⟩ | ⟨t, k, rfl, step, part, idx, cur, rfl⟩
  · exact (claim0w_all c T K lo hi f s es sm pc p4 p7 h zero step fuel).conseq
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) (fun _ _ _ result _ => result)
  · have run := resume_w c lo hi pc p4 p7 h (by omega) step cur part idx (by omega) fuel
    exact run.conseq (by omega) (fun _ _ _ result _ => result)


def completeSteps (P : Nat) : Nat :=
  let X := capacity (2 * P) + capacity (2 * P + 1)
  (capAt P + X + 1) * (200 + 4 * X + 7 * capAt P) + 100

theorem complete_w_bound (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (cursor : CursorB s P K.X K.Y sm q)
    (draws : sm ≤ K.X.length + K.Y.length) :
    SimRun im s (runB P K (capAt P + K.X.length + K.Y.length) es sm q) (completeSteps P)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ ExactCost cost ∧
        es.length + cost.blocks = xs.length ∧ cost.blocks ≤ capAt P) := by
  have run := complete_w c lo hi pc p4 p7 h cursor draws
    (capAt P + K.X.length + K.Y.length) (by unfold mu; omega)
  refine run.conseq ?_ ?_
  · have := h.dX
    have := h.dY
    have := h.capX
    have := h.capY
    unfold completeSteps unitCost
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
  · rintro u xs cost ⟨result, fair, blocks⟩ -
    exact ⟨result, fair, blocks, by have := result.held.node.bound; omega⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopBatch.Next (clob)
structure EntryOut (b : Word) (T : Leaves) (P : Nat) (F le re : List Ent)
    (lx ly : Nat → Ent → Nat × Nat) (cx cy : Nat) (Lu Ru : List Nat) (s u : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : u.pc = TopCombine.loc b 351
  comb : CombAt T P F le re lx ly cx cy Lu Ru u r.1 r.2
  grow : r.1.length ≤ F.length + r.2.length
  regs : RegsPreserved entryRegs s u
  mem : ∀ p, Away P p → u.getMem p = s.getMem p
  fair : ExactCost cost

structure JoinBatchOut (b : Word) (T : Leaves) (P : Nat) (s u : MachineState) (H' : Heap)
    (cost : ExecCost) : Prop where
  pc : u.pc = if P = 2 then TopBatch.combine (TopCombine.loc b 300)
    else TopBatch.seek (TopCombine.loc b 300)
  frame : u.getReg .x4 = addr (P - 1)
  mode : u.getReg .x7 = if P = 2 then 2 else 1
  env : Env u T (P - 1)
  fin : FinishedFrame u P (H' P)
  regs : RegsPreserved (visitRegs ++ entryRegs) s u
  mem : ∀ p, JoinKept P p → u.getMem p = s.getMem p
  fair : ExactCost cost

variable {im : Image} {b : Word}


def joinSteps2 (P : Nat) : Nat :=
  completeSteps P + (11 + (8 * (HT3.Frames.capacity (2 * P) *
    (HT3.Frames.capacity (2 * P + 1) + 1)) + hitB P * HT3.Frames.capacity P) +
    (8 * HT3.Frames.capacity P + 10))

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

private theorem wideF : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem use_entry2 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (pc : s.pc = TopCombine.loc b 300) (h : JoinAt1 T P F le re lx ly cx cy Lu Ru s) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + (8 * turns Lu Ru 0 0 + hitB P * HT3.Frames.capacity P))
      (fun u r cost => EntryOut b T P F le re lx ly cx cy Lu Ru s u r cost ∧
        cost.blocks ≤ r.2.length) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have kp := cap_pos P hP2 hP
  obtain ⟨nodeC, headC, klC, krC, gC, rC⟩ := h.two.parts hP hP2 (m := TopBatch.completed s _) rfl
  have init : TopBatch.Next.Initial (gP P F.length Lu.length Ru.length hP hP2
      (by have := h.fcap; omega) h.kl.size h.kr.size) s := by
    refine ⟨h.frame.trans (addr_w P8), ?_, by rw [h.mode]; decide, kp, ?_, ?_, ?_,
      data_of hP hP2 _ nodeC headC klC krC, ?_⟩
    · rw [h.frame, h.env.root]
      intro e
      have := congrArg BitVec.toNat e
      rw [addr_nat' P8, addr_nat' (by omega)] at this
      omega
    · show TopBatch.read s (0x92000 + 64 * P + 16) = 0x92000 + 128 * P
      rw [frame_read s P8 (show 16 < 64 by decide) rfl 0 (by decide) (by omega), h.st.left,
        if_pos hP2, addr_nat' (by omega)]
      omega
    · show TopBatch.read _ (0x92000 + 128 * P + 48) = outAt (2 * P)
      rw [frame_read _ (show 2 * P < 824 by omega) (show 48 < 64 by decide) rfl 0 (by decide)
        (by omega)]
      exact klC.out
    · show TopBatch.read _ (0x92000 + 128 * P + 52) = outAt (2 * P) + 4 * Lu.length
      rw [frame_read _ (show 2 * P < 824 by omega) (show 48 < 64 by decide) rfl 1 (by decide)
        (by omega)]
      exact klC.used
    · show TopBatch.read _ (0x92000 + 64 * P + 52) = outAt P
      exact (rC _ ⟨by omega, by omega⟩ (by omega)).trans h.used
  obtain ⟨t, st, here, ready, reg, mem, cur⟩ := TopBatch.Next.load c.batch pc init
  have comb := h.two.comb hP hP2 mem (h.shift reg) ready.ctl.mode ready.ctl.kids ready.ctl.limit
  have away (p : Word) (hp : Away P p) : t.getMem p = s.getMem p := by
    obtain ⟨-, w1, -⟩ := hp
    exact gC p (by omega) ▸ getMem_of_mem mem p
  have bound := (gP P F.length Lu.length Ru.length hP hP2 (by have := h.fcap; omega) h.kl.size
    h.kr.size).left.2.2
  have test : TopCombine.leftMore t = decide (0 < Lu.length) := by
    rw [TopCombine.leftMore, cur, ready.ctl.limit, BitVec.ult, TopBatch.Next.Layout.row,
      TopBatch.small (by omega), TopBatch.small (by omega)]
    exact decide_eq_decide.mpr (by show outAt (2 * P) < outAt (2 * P) + 4 * Lu.length ↔ _; omega)
  have regsT : RegsPreserved entryRegs s t :=
    fun r hr => reg r (fun hm => hr (List.mem_append_left _ hm))
  by_cases live : 0 < Lu.length
  · obtain ⟨v, init2, next, e, left, right⟩ := TopCombine.begin_right c.batch.combine here
      (by rw [test, decide_eq_true live]) ready.ctl.kidsSpan
    have k28 : t.getReg .x28 = TopBatch.w (0x92000 + 128 * P) := ready.ctl.kids
    have rs : TopBatch.read t (0x92000 + 128 * P + 112) = outAt (2 * P + 1) :=
      ready.data.rightStart
    rw [k28, show TopBatch.w (0x92000 + 128 * P) + 112 =
      TopBatch.w (0x92000 + 128 * P + 112) from bv_ofNat_add _ _, TopBatch.word_read, rs] at right
    have combV := comb.keep e.mem (TopBatch.Next.preserve e)
    rw [pairs_start live,
      show capAt P = HT3.Frames.capacity P from (capacity_eq hP).symm]
    have loop := use_tight c hP hP2 (turns Lu Ru 0 0) le_rfl combV next kp
      (by simp) live (Nat.zero_le _) (by rw [Nat.mul_zero, Nat.add_zero]; exact left.trans cur)
      (by rw [Nat.mul_zero, Nat.add_zero]; exact right)
    simp only [List.length_nil, Nat.sub_zero] at loop
    refine (SimRun.steps_then (st.trans init2) loop).conseq (by omega) ?_
    rintro u r cost ⟨c', ⟨hl, hb⟩, -, rfl⟩ -
    refine ⟨⟨hl.pc, hl.comb, hl.grow, ?_, fun p hp => ((hl.mem p hp).trans
      (getMem_of_mem e.mem p)).trans (away p hp), ExactCost.add (straight (st.trans init2)) hl.fair⟩,
      by simp only [ExecCost.add, List.length_nil] at hb ⊢; omega⟩
    exact (regsT.trans e.regs (fun _ e => e) (fun r hr => List.mem_append_left _ hr)).trans
      hl.regs (fun _ e => e) (fun r hr => List.mem_append_right _ hr)
  · have pn : pairsB P le re Lu Ru = [] := by
      rw [List.eq_nil_of_length_eq_zero (by omega : Lu.length = 0)]; rfl
    rw [pn, List.take_nil, useB_nil]
    have jump := TopCombine.end_left c.batch.combine here (by rw [test, decide_eq_false live])
    refine (SimRun.of_steps_val (F, []) (st.trans jump)).conseq (by omega) ?_
    let v := t.setPC (TopCombine.loc b 351)
    have vmem : v.mem = t.mem := rfl
    have vregs : RegsPreserved clob t v := fun _ _ => rfl
    have combJ : CombAt T P F le re lx ly cx cy Lu Ru v F [] := comb.keep vmem vregs
    have regsJ : RegsPreserved entryRegs s v := fun r hr => (vregs r (fun hm => hr
      (List.mem_append_right _ (clob_loop r hm)))).trans (regsT r hr)
    have awayJ : ∀ p, Away P p → v.getMem p = s.getMem p :=
      fun p hp => (getMem_of_mem vmem p).trans (away p hp)
    rintro u r cost ⟨rfl, rfl, rfl⟩ -
    exact ⟨⟨rfl, combJ, by simp, regsJ, awayJ, straight (st.trans jump)⟩, Nat.zero_le _⟩


structure JoinStep2 (b : Word) (T : Leaves) (P : Nat) (F : List Ent) (u t : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : t.pc = if P = 2 then TopBatch.combine (TopCombine.loc b 300)
    else TopBatch.seek (TopCombine.loc b 300)
  frame : t.getReg .x4 = addr (P - 1)
  mode : t.getReg .x7 = if P = 2 then 2 else 1
  env : Env t T (P - 1)
  kid : Kid t P r.1 (joinLR P) (2 * HT3.Frames.capacity P) (loneB r.1 r.2)
  comp : compOf t P = (lists P).toNat + 32 * F.length
  bound : F.length ≤ min (HT3.Frames.capacity P) r.1.length
  regs : RegsPreserved entryRegs u t
  mem : ∀ p, Away P p → t.getMem p = u.getMem p
  fair : ExactCost cost
  blocks : cost.blocks ≤ HT3.Frames.capacity P

theorem join_step2 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {u : MachineState}
    {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
    (pc : u.pc = TopCombine.loc b 300) (h : JoinAt1 T P F le re lx ly cx cy Lu Ru u) :
    SimRun im u (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + (8 * turns Lu Ru 0 0 + hitB P * HT3.Frames.capacity P) +
        (8 * HT3.Frames.capacity P + 10))
      (fun t r cost => JoinStep2 b T P F u t r cost) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  refine (use_entry2 c hP hP2 pc h).then_steps_var fun v r c1 ⟨eo, hb⟩ _ => ?_
  obtain ⟨t, k, run, budget, done⟩ := use_finish c hP hP2 eo.pc eo.comb
  have c40 : t.getMem (frameAt P 40) = v.getMem (frameAt P 40) :=
    done.mem _ (by rw [frame_nat P8 (by decide)]; omega)
      (by rw [frame_nat P8 (by decide)]; omega)
  have comp : compOf t P = (lists P).toNat + 32 * F.length := by
    rw [compOf, half, c40, ← half, ← frame_read v P8 (show 40 < 64 by decide) rfl 1 (by decide)
      (x := 0x92000 + 64 * P + 44) (by omega)]
    exact eo.comb.head.comp
  have dj : ∀ r ∈ portRegs, r ∉ ([.x4, .x7, .x8, .x9, .x13, .x14, .x15] : List Reg) := by
    decide
  have env : Env t T (P - 1) :=
    eo.comb.env.keep le_rfl (fun r hr => done.regs r (dj r hr))
      (fun p lo hi => done.mem p (by omega) (by omega))
      (fun i _ hi h3 off ho => done.mem _
        (by have := frame_nat h3 (show off < 64 by simp at ho; omega); simp at ho; omega)
        (by have := frame_nat h3 (show off < 64 by simp at ho; omega); simp at ho; omega))
      ((done.mem _ (by simp; omega) (by simp; omega)).trans eo.comb.env.tree)
  refine ⟨k, k, t, budget, run, done.pc, done.frame, done.mode, env, done.kid, comp,
    Nat.le_min.mpr ⟨eo.comb.fcap, eo.comb.pre.length_le⟩,
    eo.regs.trans done.regs (fun _ e => e) (by decide), fun p hp => ?_,
    ExactCost.add eo.fair (straight run), ?_⟩
  swap
  · have := eo.comb.size
    simp only [ExecCost.add]
    omega
  have w := hp
  obtain ⟨-, w1, w2⟩ := w
  exact (done.mem p (by omega) w2).trans (eo.mem p hp)

private theorem half_keep {u s : MachineState} {p : Word} (e : u.getMem p = s.getMem p)
    (k : Nat) : half u p k = half s p k := by
  rw [half, e, ← half]

variable {H : Heap}

theorem join_batch2 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps2 P)
      (fun u H' cost => (JoinBatchOut b T P s u H' cost ∧
        cost.blocks ≤ 2 * HT3.Frames.capacity P) ∧ Completed H P H') := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have xl := chOf_X H P h.left.done_le
  have yl := chOf_Y H P h.right.done_le
  have sl := h.left.kid.size
  have sr := h.right.kid.size
  have t1 : turns (H (2 * P)).use (H (2 * P + 1)).use 0 0 ≤
      HT3.Frames.capacity (2 * P) * (HT3.Frames.capacity (2 * P + 1) + 1) := by
    unfold turns
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul sl (by omega))
  refine SimRun.inv ?_ (batchNode_completed T P H)
  rw [batchNode_join hP2 (by rw [xl, yl])]
  have run1 := (complete_w_bound c hP hP2 h.pc h.frame h.mode h.held h.cursor h.draws).inv
    (runB_smallLR _ hP2 h.held h.cursor h.small)
  refine (bind_flat run1 (m₂ := 11 + (8 * turns (H (2 * P)).use (H (2 * P + 1)).use 0 0 +
      hitB P * HT3.Frames.capacity P) + (8 * HT3.Frames.capacity P + 10) + 0)
      fun u F c1 hp _ => ?_).conseq (by unfold joinSteps2; omega) (fun _ _ _ hq _ => hq)
  obtain ⟨⟨lo, fair1, -, blk1⟩, -, smallF⟩ := hp
  obtain ⟨kl, kr⟩ := h.kids hP hP2 lo.mem
  have keepF (off k : Nat) (ho : off < 64) (al : off % 8 = 0) (ne : off ≠ 24)
      (n0 : 0 < off) (hk : k < 2)
      (x : Nat) (hx : x = 0x92000 + 64 * P + off + 4 * k) :
      TopBatch.read u x = TopBatch.read s x := by
    rw [frame_read u P8 ho al k hk hx, frame_read s P8 ho al k hk hx]
    refine half_keep (lo.mem _ ?_ (frame_ne P8 P8 ho (by decide) (Or.inr ne))) k
    rintro (⟨a1, a2⟩ | e | ⟨a1, a2⟩)
    · rw [frame_nat P8 ho] at a2; omega
    · have := congrArg BitVec.toNat e
      rw [frame_nat P8 ho, addr_nat' P8] at this
      omega
    · rw [frame_nat P8 ho] at a1
      have := (wideF P P8).1
      omega
  have ja : JoinAt1 T P F (H (2 * P)).es (H (2 * P + 1)).es (lrOf (2 * P)) (lrOf (2 * P + 1))
      (cOf (2 * P)) (cOf (2 * P + 1)) (H (2 * P)).use (H (2 * P + 1)).use u :=
    { frame := lo.frame
      mode := lo.mode
      env := lo.held.env.keep (by omega) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ _ _ _ => rfl) lo.held.env.tree
      st := lo.held.env.statics P (by omega) le_rfl P8
      node := ⟨lo.held.node.start, lo.held.node.finish,
        lo.held.node.bound.trans (by have := capAt_le hP; omega), lo.held.node.small,
        lo.held.node.slots⟩
      fcap := lo.held.node.bound.trans (capAt_le hP)
      kl := kl
      kr := kr
      out := (keepF 48 0 (by decide) rfl (by decide) (by decide) (by decide) _
        (by omega)).trans h.out
      stop := (keepF 56 0 (by decide) rfl (by decide) (by decide) (by decide) _
        (by omega)).trans h.stop
      used := (keepF 48 1 (by decide) rfl (by decide) (by decide) (by decide) _
        (by omega)).trans h.used
      small := smallF }
  refine bind_flat (m₂ := 0) (join_step2 c hP hP2 lo.pc ja) fun t r c2 js _ => ?_
  refine (SimRun.of_steps_val (setH H P ⟨r.1, (H P).s, (H P).q, F.length, loneB r.1 r.2⟩)
    (Steps.refl t)).conseq le_rfl ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ -
  refine ⟨⟨js.pc, js.frame, js.mode, js.env, ?_, ?_, fun p hp => ?_, ?_⟩, ?_⟩
  · show FinishedFrame _ P (setH H P _ P)
    rw [setH, if_pos rfl]
    have n412 : ¬ 412 ≤ P := by omega
    refine ⟨?_, js.comp, js.bound, fun h4 => absurd h4 n412⟩
    simp only [if_neg n412]
    exact js.kid
  · exact lo.regs.trans js.regs (fun r hr => List.mem_append.mpr (.inl hr))
      (fun r hr => List.mem_append.mpr (.inr hr))
  · refine (js.mem p hp.1).trans (lo.mem p (fun w => hp.1.1 ?_) hp.2)
    rcases w with a | a | ⟨a1, a2⟩
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨a1, by have := capAt_le hP; omega⟩)
  · simpa only [ExecCost.add, Nat.add_zero] using ExactCost.add fair1 (ExactCost.add js.fair (by simp [ExactCost] : ExactCost ⟨0,0,0,0⟩))
  · have := js.blocks
    have e : capAt P = HT3.Frames.capacity P := (capacity_eq hP).symm
    simp only [ExecCost.add]
    omega
end

end Alias29.U2752.Top.Mem.Meter
