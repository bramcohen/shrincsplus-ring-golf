import Top2752ScanUseEntry

/-!
# The combine of a join in the retry pass, with the retry pass mode

Status: proves `use_entry` and `join_combine` of `Top2752ScanUseEntry` from `JoinAt1`, which asks
x7 = 1 at 300 (the mode `batch` sets for the retry pass, and the mode `LoopOut` of
`Top2752ScanLoopB` ends with) in place of x7 = 2; not shown: the facts `JoinAt1` takes as given.

Definitions.
* `JoinAt1`: the fields of `JoinAt` with `mode : x7 = 1`. The combine's load sets x7 = 2 itself,
  so the entry only uses x7 ≠ 0.
* `JoinAt1.two`: `JoinAt` holds at `s.setReg .x7 2`, which has the same memory and the same
  registers apart from x7; `JoinAt1.shift` moves a `RegsPreserved TopCombine.scratch` from `s` to
  that state (x7 is in `TopCombine.scratch`).

Statements, for `2 ≤ P < 412`.
* `use_entry1`: from `JoinAt1` at 300 the run simulates
  `useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F []` and ends at 351 in `CombAt`.
* `join_combine1`: from `JoinAt1` at 300 to the end of the filter, with post `JoinOut`.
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

/-- `JoinAt` in the retry pass mode: x7 = 1 at 300. -/
structure JoinAt1 (T : Leaves) (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (s : MachineState) : Prop where
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 1
  env : Env s T (P - 1)
  st : Static s P
  node : Node s P F (joinLR P) (2 * HT3.Frames.capacity P)
  fcap : F.length ≤ HT3.Frames.capacity P
  kl : Kid s (2 * P) le lx cx Lu
  kr : Kid s (2 * P + 1) re ly cy Ru
  /-- Taken as given: OUT. -/
  out : TopBatch.read s (0x92000 + 64 * P + 48) = outAt P
  /-- Taken as given: STOP = OUT + 4 cap. -/
  stop : TopBatch.read s (0x92000 + 64 * P + 56) = outAt P + 4 * HT3.Frames.capacity P
  /-- Taken as given: USED = OUT. -/
  used : TopBatch.read s (0x92000 + 64 * P + 52) = outAt P
  /-- Taken as given. -/
  small : SmallLR F

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat}
  {cx cy : Nat} {Lu Ru : List Nat}

private theorem reg_two (s : MachineState) (r : Reg) (hr : r ≠ .x7) :
    (s.setReg .x7 2).getReg r = s.getReg r :=
  MachineState.getReg_setReg_ne _ _ _ _ (fun e => hr (by subst e; rfl))

private theorem mem_two (s : MachineState) (p : Word) :
    (s.setReg .x7 2).getMem p = s.getMem p := by
  simp only [MachineState.getMem_setReg]

theorem JoinAt1.two {s : MachineState} (h : JoinAt1 T P F le re lx ly cx cy Lu Ru s) :
    JoinAt T P F le re lx ly cx cy Lu Ru (s.setReg .x7 2) where
  frame := (reg_two s .x4 (by decide)).trans h.frame
  mode := MachineState.getReg_setReg_eq (r := .x7) (by decide)
  env := h.env.keep le_rfl (fun r hr => reg_two s r (fun e => by subst e; revert hr; decide))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) h.env.tree
  st := static_congr (fun _ _ => mem_two s _) h.st
  node := node_congr (fun _ _ => mem_two s _) h.node
  fcap := h.fcap
  kl := h.kl.keep (fun _ _ => mem_two s _) (mem_two s _) (fun _ _ => rfl)
  kr := h.kr.keep (fun _ _ => mem_two s _) (mem_two s _) (fun _ _ => rfl)
  out := h.out
  stop := h.stop
  used := h.used
  small := h.small

theorem JoinAt1.shift {s t : MachineState} (_h : JoinAt1 T P F le re lx ly cx cy Lu Ru s)
    (regs : RegsPreserved TopCombine.scratch s t) :
    RegsPreserved TopCombine.scratch (s.setReg .x7 2) t :=
  fun r hr => (regs r hr).trans (reg_two s r (fun e => hr (by subst e; decide))).symm

set_option maxRecDepth 8000 in
theorem use_entry1 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (pc : s.pc = TopCombine.loc b 300) (h : JoinAt1 T P F le re lx ly cx cy Lu Ru s) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + turns Lu Ru 0 0 * turnB P)
      (fun u r cost => EntryOut b T P F le re lx ly cx cy Lu Ru s u r cost) := by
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
    have loop := use_loop c hP hP2 (turns Lu Ru 0 0) le_rfl combV next kp
      (by simp) live (Nat.zero_le _) (by rw [Nat.mul_zero, Nat.add_zero]; exact left.trans cur)
      (by rw [Nat.mul_zero, Nat.add_zero]; exact right)
    simp only [List.length_nil, Nat.sub_zero] at loop
    refine (SimRun.steps_then (st.trans init2) loop).conseq (by omega) ?_
    rintro u r cost ⟨c', hl, -, rfl⟩ -
    refine ⟨hl.pc, hl.comb, hl.grow, ?_, fun p hp => ((hl.mem p hp).trans
      (getMem_of_mem e.mem p)).trans (away p hp), Fair.add (fair_steps (st.trans init2)) hl.fair⟩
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
    exact ⟨rfl, combJ, by simp, regsJ, awayJ, fair_steps (st.trans jump)⟩

theorem join_combine1 (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    {s : MachineState} (pc : s.pc = TopCombine.loc b 300)
    (h : JoinAt1 T P F le re lx ly cx cy Lu Ru s) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + turns Lu Ru 0 0 * turnB P + (8 * HT3.Frames.capacity P + 10))
      (fun t r cost => JoinOut b P F s t r cost) := by
  refine (use_entry1 c hP hP2 pc h).then_steps_var fun u r c1 eo _ => ?_
  obtain ⟨t, k, run, budget, done⟩ := use_finish c hP hP2 eo.pc eo.comb
  refine ⟨k, k, t, budget, run, done.pc, done.frame, done.mode, done.kid, eo.grow,
    eo.regs.trans done.regs (fun _ e => e) (by decide), fun p hp => ?_,
    Fair.add eo.fair (fair_steps run)⟩
  have w := hp
  obtain ⟨-, w1, w2⟩ := w
  exact (done.mem p (by omega) w2).trans (eo.mem p hp)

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
      (getMem_of_mem e.mem p)).trans (away p hp), Fair.add (fair_steps (st.trans init2)) hl.fair⟩,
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
    exact ⟨⟨rfl, combJ, by simp, regsJ, awayJ, fair_steps (st.trans jump)⟩, Nat.zero_le _⟩

end Alias29.U2752.Top.Mem
