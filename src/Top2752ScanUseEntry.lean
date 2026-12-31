import Top2752ScanUseLoop

/-!
# The combine of a join in the retry pass: entry at 300 and finish at 351

Status: proves the combine of join `P` from `batch_draw` (`TopCombine.loc b 300`) through the
list pairing loop and the filter at `loc b 351`, against `useB` and `loneB`; not shown: the
order of the joins (`batchDown`) and the facts taken here as given.

Definitions.
* `JoinAt T P F le re lx ly cx cy Lu Ru s`: at `s`, x4 = frame `P`, x7 = 2, `Env s T (P - 1)`,
  `Static s P`, frame `P` holds `F` (`Node`, two capacities, at most one capacity long), the
  children are `Kid`s with outputs `Lu`, `Ru`. Taken as given, as fields: OUT = `outAt P`,
  STOP = OUT + 4 cap, USED = OUT, and `SmallLR F`.
* `entryRegs`: the registers the combine may change before the filter.
* `JoinDone`: the state after the filter: x4 = frame `P - 1`, the jump to the root pair
  (`P = 2`) or to the next seek, frame `P` is a `Kid` with output `loneB es out`.

Statements, for `2 ≤ P < 412`.
* `use_entry`: from `JoinAt` at 300 the run simulates
  `useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F []`, as in `batchNode`, and ends at
  351 in `CombAt` with the model's lists.
* `use_finish`: from `CombAt` at 351 the filter ends in `JoinDone`.
* `join_combine`: the two together, from 300 to the end of the filter.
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

structure JoinAt (T : Leaves) (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (s : MachineState) : Prop where
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 2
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

theorem cap_pos : ∀ P, P < 412 → 2 ≤ P → 0 < HT3.Frames.capacity P := by
  decide +kernel

/-! ### The words after `completed` -/

theorem JoinAt.parts (hP : 2 ≤ P) (hP2 : P < 412) {s m : MachineState}
    (h : JoinAt T P F le re lx ly cx cy Lu Ru s)
    (mem : m.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem) :
    Node m P F (joinLR P) (2 * HT3.Frames.capacity P) ∧ Head m P F.length ∧
      Kid m (2 * P) le lx cx Lu ∧ Kid m (2 * P + 1) re ly cy Ru ∧
      (∀ z : Word, z.toNat + 8 ≤ 0x92000 + 64 * P + 44 ∨ 0x92000 + 64 * P + 48 ≤ z.toNat →
        m.getMem z = s.getMem z) ∧
      (∀ q, TopBatch.Valid q → q ≠ 0x92000 + 64 * P + 44 →
        TopBatch.read m q = TopBatch.read s q) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have OK := out_kids P hP2
  have OE := out_eq P P8
  have M := lists_mono (show 2 * P < 2 * P + 1 by omega) (by omega)
  have L0 := (out_facts P P8).2.2.2.2
  have vn : TopBatch.Valid (0x92000 + 64 * P + 44) := ⟨by omega, by omega⟩
  have g (z : Word) (hz : z.toNat + 8 ≤ 0x92000 + 64 * P + 44 ∨
      0x92000 + 64 * P + 48 ≤ z.toNat) : m.getMem z = s.getMem z := by
    rw [getMem_of_mem mem, TopBatch.completed, TopBatch.mem_other _ _ vn z (by omega)]
  have r (q : Nat) (vq : TopBatch.Valid q) (ne : q ≠ 0x92000 + 64 * P + 44) :
      TopBatch.read m q = TopBatch.read s q := by
    rw [TopBatch.read_congr mem, TopBatch.completed, TopBatch.read_other _ _ vn vq (Ne.symm ne)]
  have kid (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (c : Nat)
      (hc : c ≤ 2 * HT3.Frames.capacity j) (p : Word) (hp : Own j c p) :
      m.getMem p = s.getMem p := by
    have := own_far (by omega) hc hp
    apply g; rcases hj with rfl | rfl <;> omega
  have kidr (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (U : List Nat)
      (hU : U.length ≤ HT3.Frames.capacity j) (i : Nat) (hi : i < U.length) :
      TopBatch.read m (outAt j + 4 * i) = TopBatch.read s (outAt j + 4 * i) := by
    have E := out_eq j (by omega)
    have A := (out_facts j (by omega)).1
    have A2 := (out_facts j (by omega)).2.1
    rcases hj with rfl | rfl
    · exact r _ ⟨by omega, by omega⟩ (by omega)
    · exact r _ ⟨by omega, by omega⟩ (by omega)
  have k48 (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) :
      m.getMem (frameAt j 48) = s.getMem (frameAt j 48) := by
    have := frame_nat (i := j) (by omega) (show 48 < 64 by decide)
    apply g; rcases hj with rfl | rfl <;> omega
  have bd := h.node.bound
  have endE : TopBatch.read s (0x92000 + 64 * P + 4) = (lists P).toNat + 32 * F.length := by
    rw [frame_read s P8 (show 0 < 64 by decide) rfl 1 (by decide) (by omega)]
    exact h.node.finish
  have endB : TopBatch.read s (0x92000 + 64 * P + 4) < 2^32 := by
    unfold TopBatch.read; exact BitVec.isLt _
  have left : TopBatch.read s (0x92000 + 64 * P + 16) = 0x92000 + 128 * P := by
    rw [frame_read s P8 (show 16 < 64 by decide) rfl 0 (by decide) (by omega), h.st.left,
      if_pos hP2, addr_nat' (by omega)]
    omega
  refine ⟨node_congr (fun p hp => ?_) h.node, ⟨?_, ?_, ?_, ?_⟩,
    h.kl.keep (kid _ (.inl rfl) _ h.kl.cap) (k48 _ (.inl rfl)) (kidr _ (.inl rfl) _ h.kl.size),
    h.kr.keep (kid _ (.inr rfl) _ h.kr.cap) (k48 _ (.inr rfl)) (kidr _ (.inr rfl) _ h.kr.size),
    g, r⟩
  · have := own_far P8 le_rfl hp
    exact g _ (by omega)
  · rw [TopBatch.read_congr mem, TopBatch.completed, TopBatch.read_same _ _ endB, endE]
  · exact (r _ ⟨by omega, by omega⟩ (by omega)).trans h.out
  · exact (r _ ⟨by omega, by omega⟩ (by omega)).trans h.stop
  · exact (r _ ⟨by omega, by omega⟩ (by omega)).trans left

theorem JoinAt.comb (hP : 2 ≤ P) (hP2 : P < 412) {s t : MachineState}
    (h : JoinAt T P F le re lx ly cx cy Lu Ru s)
    (mem : t.mem = (TopBatch.completed s (0x92000 + 64 * P)).mem)
    (regs : RegsPreserved TopCombine.scratch s t) (mode : t.getReg .x7 = 2)
    (kids : t.getReg .x28 = TopBatch.w (0x92000 + 128 * P))
    (limit : t.getReg .x30 = TopBatch.w (outAt (2 * P) + 4 * Lu.length)) :
    CombAt T P F le re lx ly cx cy Lu Ru t F [] := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  obtain ⟨node, head, kl, kr, g, r⟩ := h.parts hP hP2 mem
  have st : Static t P := by
    have e (off : Nat) (ho : off ≤ 32) : t.getMem (frameAt P off) = s.getMem (frameAt P off) :=
      g _ (by rw [frame_nat P8 (show off < 64 by omega)]; omega)
    have s1 := h.st.limit
    have s2 := h.st.modulus
    have s3 := h.st.left
    have s4 := h.st.parent
    have s5 := h.st.header
    unfold half at s1 s2 s3 s4
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h4 => absurd h4 (by omega)⟩
    · unfold half; rw [e 8 (by decide)]; exact s1
    · unfold half; rw [e 8 (by decide)]; exact s2
    · unfold half; rw [e 16 (by decide)]; exact s3
    · unfold half; rw [e 16 (by decide)]; exact s4
    · rw [e 32 (by decide)]; exact s5
  refine ⟨(regs .x4 (by decide)).trans h.frame, mode, kids, limit,
    h.env.keep le_rfl (RegsPreserved.ports regs (by decide)) (fun p lo hi => g p (by omega))
      (fun i _ hi h3 off ho => ?_) ((g _ (by simp; omega)).trans h.env.tree),
    st, node, List.prefix_refl F, h.fcap, head, kl, kr, trivial,
    (r _ ⟨by omega, by omega⟩ (by omega)).trans (by rw [h.used]; simp), by simp, by simp,
    h.small⟩
  have o : off ≤ 48 := by simp at ho; omega
  have := frame_nat h3 (show off < 64 by omega)
  exact g _ (by omega)

/-! ### Entry at 300 -/

/-- The registers the combine may change before the filter. -/
def entryRegs : List Reg := TopCombine.scratch ++ loopRegs

structure EntryOut (b : Word) (T : Leaves) (P : Nat) (F le re : List Ent)
    (lx ly : Nat → Ent → Nat × Nat) (cx cy : Nat) (Lu Ru : List Nat) (s u : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : u.pc = TopCombine.loc b 351
  comb : CombAt T P F le re lx ly cx cy Lu Ru u r.1 r.2
  grow : r.1.length ≤ F.length + r.2.length
  regs : RegsPreserved entryRegs s u
  mem : ∀ p, Away P p → u.getMem p = s.getMem p
  fair : Fair cost

set_option maxRecDepth 8000 in
theorem use_entry (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (pc : s.pc = TopCombine.loc b 300) (h : JoinAt T P F le re lx ly cx cy Lu Ru s) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + turns Lu Ru 0 0 * turnB P)
      (fun u r cost => EntryOut b T P F le re lx ly cx cy Lu Ru s u r cost) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have kp := cap_pos P hP2 hP
  obtain ⟨nodeC, headC, klC, krC, gC, rC⟩ := h.parts hP hP2 (m := TopBatch.completed s _) rfl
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
  have comb := h.comb hP hP2 mem reg ready.ctl.mode ready.ctl.kids ready.ctl.limit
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

/-! ### Finish at 351 -/

structure JoinDone (b : Word) (P : Nat) (es : List Ent) (out : List Nat) (u t : MachineState) :
    Prop where
  pc : t.pc = if P = 2 then TopBatch.combine (TopCombine.loc b 300)
    else TopBatch.seek (TopCombine.loc b 300)
  frame : t.getReg .x4 = addr (P - 1)
  mode : t.getReg .x7 = if P = 2 then 2 else 1
  kid : Kid t P es (joinLR P) (2 * HT3.Frames.capacity P) (loneB es out)
  regs : RegsPreserved [.x4, .x7, .x8, .x9, .x13, .x14, .x15] u t
  mem : ∀ z : Word, (z.toNat + 8 ≤ 0x92000 + 64 * P + 52 ∨ 0x92000 + 64 * P + 56 ≤ z.toNat) →
    (z.toNat + 8 ≤ outAt P ∨ outAt P + 4 * HT3.Frames.capacity P ≤ z.toNat) →
    t.getMem z = u.getMem z

theorem use_finish (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    {u : MachineState} {es : List Ent} {out : List Nat} (pc : u.pc = TopCombine.loc b 351)
    (h : CombAt T P F le re lx ly cx cy Lu Ru u es out) :
    ∃ t k, Steps im u k k t ∧ k ≤ 8 * HT3.Frames.capacity P + 10 ∧
      JoinDone b P es out u t := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have OE := out_eq P P8
  obtain ⟨t, run, budget, done, -, -⟩ := TopBatch.Next.finish c.batch (h.ready hP hP2) pc
  have budget : TopBatch.filterCost u (0x92000 + 64 * P) (itemsOf u P out) ≤
      8 * HT3.Frames.capacity P + 10 := budget
  have dpc : t.pc = if TopBatch.w (0x92000 + 64 * P - 64) = u.getReg .x6 then
      TopBatch.combine (TopCombine.loc b 300) else TopBatch.seek (TopCombine.loc b 300) := done.pc
  have dcur : t.getReg .x4 = TopBatch.w (0x92000 + 64 * P - 64) := done.cursor
  have dmode : t.getReg .x7 = if TopBatch.w (0x92000 + 64 * P - 64) = u.getReg .x6 then
      u.getReg .x7 else 1 := done.mode
  have dused : TopBatch.read t (0x92000 + 64 * P + 52) =
      outAt P + 4 * (TopBatch.survivors (itemsOf u P out)).length := done.used
  have ddata : TopBatch.Output t (outAt P) (TopBatch.survivors (itemsOf u P out)) := done.data
  have dwords : ∀ q, TopBatch.Valid q → q ≠ 0x92000 + 64 * P + 52 →
      (q < outAt P ∨ outAt P + 4 * (TopBatch.survivors (itemsOf u P out)).length ≤ q) →
      TopBatch.read t q = TopBatch.read u q := done.words
  have dmem : ∀ z : Word, (z.toNat + 8 ≤ 0x92000 + 64 * P + 52 ∨
      0x92000 + 64 * P + 56 ≤ z.toNat) → (z.toNat + 8 ≤ outAt P ∨
      outAt P + 4 * (TopBatch.survivors (itemsOf u P out)).length ≤ z.toNat) →
      t.getMem z = u.getMem z := done.mem
  have surv := survivors_of hP2 h.node le_rfl out h.idx
  have slen : (TopBatch.survivors (itemsOf u P out)).length = (loneB es out).length := by
    rw [surv, List.length_map]
  have lsize : (loneB es out).length ≤ HT3.Frames.capacity P :=
    (List.length_filter_le _ _).trans h.size
  have x6 : u.getReg .x6 = addr 1 := h.env.root
  have cond : (TopBatch.w (0x92000 + 64 * P - 64) = u.getReg .x6) ↔ P = 2 := by
    rw [x6]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [addr_nat' (by omega), TopBatch.small (by omega)] at this
      omega
    · intro e; subst e; rfl
  have mem (z : Word) (h1 : z.toNat + 8 ≤ 0x92000 + 64 * P + 52 ∨
      0x92000 + 64 * P + 56 ≤ z.toNat)
      (h2 : z.toNat + 8 ≤ outAt P ∨ outAt P + 4 * HT3.Frames.capacity P ≤ z.toNat) :
      t.getMem z = u.getMem z :=
    dmem z h1 (by rw [slen]; omega)
  have words (q : Nat) (vq : TopBatch.Valid q) (ne : q ≠ 0x92000 + 64 * P + 52)
      (out' : q < outAt P) : TopBatch.read t q = TopBatch.read u q :=
    dwords q vq ne (.inl out')
  refine ⟨t, _, run, budget, ?_, dcur.trans ?_, ?_, ⟨node_congr (fun p hp => ?_) h.node,
    le_rfl, ?_, ?_, ?_, ?_, lsize⟩, done.regs, mem⟩
  · rw [dpc]
    by_cases P2 : P = 2
    · rw [if_pos (cond.mpr P2), if_pos P2]
    · rw [if_neg (fun e => P2 (cond.mp e)), if_neg P2]
  · rw [addr_w (by omega)]; congr 1; omega
  · rw [dmode, h.mode]
    by_cases P2 : P = 2
    · rw [if_pos (cond.mpr P2), if_pos P2]
    · rw [if_neg (fun e => P2 (cond.mp e)), if_neg P2]
  · have := own_far P8 le_rfl hp
    exact mem _ (by omega) (by omega)
  · rw [← frame_read t P8 (show 48 < 64 by decide) rfl 0 (by decide)
      (x := 0x92000 + 64 * P + 48) (by omega),
      words _ ⟨by omega, by omega⟩ (by omega) (by omega)]
    exact h.head.out
  · rw [← frame_read t P8 (show 48 < 64 by decide) rfl 1 (by decide)
      (x := 0x92000 + 64 * P + 52) (by omega), dused, slen]
  · have := ddata
    rw [surv] at this
    exact this
  · intro i hi
    exact h.idx i (List.mem_filter.mp hi).1

/-! ### From 300 to the end of the filter -/

structure JoinOut (b : Word) (P : Nat) (F : List Ent) (s t : MachineState)
    (r : List Ent × List Nat) (cost : ExecCost) : Prop where
  pc : t.pc = if P = 2 then TopBatch.combine (TopCombine.loc b 300)
    else TopBatch.seek (TopCombine.loc b 300)
  frame : t.getReg .x4 = addr (P - 1)
  mode : t.getReg .x7 = if P = 2 then 2 else 1
  kid : Kid t P r.1 (joinLR P) (2 * HT3.Frames.capacity P) (loneB r.1 r.2)
  grow : r.1.length ≤ F.length + r.2.length
  regs : RegsPreserved entryRegs s t
  mem : ∀ p, Away P p → t.getMem p = s.getMem p
  fair : Fair cost

theorem join_combine (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    {s : MachineState} (pc : s.pc = TopCombine.loc b 300)
    (h : JoinAt T P F le re lx ly cx cy Lu Ru s) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + turns Lu Ru 0 0 * turnB P + (8 * HT3.Frames.capacity P + 10))
      (fun t r cost => JoinOut b P F s t r cost) := by
  refine (use_entry c hP hP2 pc h).then_steps_var fun u r c1 eo _ => ?_
  obtain ⟨t, k, run, budget, done⟩ := use_finish c hP hP2 eo.pc eo.comb
  refine ⟨k, k, t, budget, run, done.pc, done.frame, done.mode, done.kid, eo.grow,
    eo.regs.trans done.regs (fun _ e => e) (by decide), fun p hp => ?_,
    Fair.add eo.fair (fair_steps run)⟩
  have w := hp
  obtain ⟨-, w1, w2⟩ := w
  exact (done.mem p (by omega) w2).trans (eo.mem p hp)

#print axioms JoinAt.parts
#print axioms JoinAt.comb
#print axioms use_entry
#print axioms use_finish
#print axioms join_combine

end Alias29.U2752.Top.Mem
