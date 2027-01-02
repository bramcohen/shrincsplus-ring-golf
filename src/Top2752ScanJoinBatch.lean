import Top2752ScanJoinOne
import Top2752ScanLoopEntry
import Top2752ScanMoreIndices
import Top2752ScanFinished
import Top2752ScanDescend

/-!
# One join of the retry pass: `batchNode` at a join

Status: proves that the machine simulates `batchNode T P H` at a join `2 ≤ P < 412` of the retry
pass, from `seek` at frame `P` to the end of its filter, and that frame `P` is then a
`FinishedFrame`; not shown: the order of the frames (`batchDown`) and the facts taken here as
given.

Definitions.
* `chOf H P`: the children's data for `Top2752ScanLoopB`: the complete prefixes
  `(H 2P).es.take (H 2P).done` and `(H (2P+1)).es.take (H (2P+1)).done`, the rest of each
  child list, and each child's slot labels and capacity as a `FinishedFrame` records them.
* `JoinPre T P H s`: at `s`, seek of the batch code with x4 = frame `P`, x7 = 1, `HeldW` for
  `chOf H P` with frame `P` holding `(H P).es`, `CursorB` for the saved half-step and queue,
  both children are `FinishedFrame`s. Taken as given, as fields: OUT = `outAt P`,
  STOP = OUT + 4 cap, USED = OUT for frame `P`, and `SmallLR (H P).es`.
* `JoinBatchOut`: the post: the jump to the root pair (`P = 2`) or to the next seek, x4 =
  frame `P - 1`, frame `P` is a `FinishedFrame` of the result, the registers outside
  `visitRegs ++ entryRegs` and the memory outside frame `P`'s writes, its words 24 and 40 to
  55 and its output list are kept, and the cost is `Fair`.
* `joinSteps P`: the step allowance, from the capacities of `P` and its children.

Statement. `join_batch`: from `JoinPre` the run simulates `batchNode T P H` within
`joinSteps P` steps, with post `JoinBatchOut`, and the result is `Completed H P`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {b : Word}

/-- The slot labels of a finished frame. -/
def lrOf (i : Nat) : Nat → Ent → Nat × Nat := if 412 ≤ i then tipLR else joinLR i

/-- The slot capacity of a finished frame. -/
def cOf (i : Nat) : Nat := if 412 ≤ i then 5 else 2 * HT3.Frames.capacity i

/-- The children's data of join `P` in the heap `H`. -/
def chOf (H : Heap) (P : Nat) : Ch :=
  ⟨(H (2 * P)).es.take (H (2 * P)).done, (H (2 * P + 1)).es.take (H (2 * P + 1)).done,
    (H (2 * P)).es.drop (H (2 * P)).done, (H (2 * P + 1)).es.drop (H (2 * P + 1)).done,
    lrOf (2 * P), lrOf (2 * P + 1), cOf (2 * P), cOf (2 * P + 1)⟩

structure JoinPre (b : Word) (T : Leaves) (P : Nat) (H : Heap) (s : MachineState) : Prop where
  pc : s.pc = TopCombine.loc b 141
  frame : s.getReg .x4 = addr P
  mode : s.getReg .x7 = 1
  held : HeldW T P (chOf H P) s (H P).es
  cursor : CursorB s P (chOf H P).X (chOf H P).Y (H P).s (H P).q
  draws : (H P).s ≤ (chOf H P).X.length + (chOf H P).Y.length
  left : FinishedFrame s (2 * P) (H (2 * P))
  right : FinishedFrame s (2 * P + 1) (H (2 * P + 1))
  /-- Taken as given: OUT. -/
  out : TopBatch.read s (0x92000 + 64 * P + 48) = outAt P
  /-- Taken as given: STOP = OUT + 4 cap. -/
  stop : TopBatch.read s (0x92000 + 64 * P + 56) = outAt P + 4 * HT3.Frames.capacity P
  /-- Taken as given: USED = OUT. -/
  used : TopBatch.read s (0x92000 + 64 * P + 52) = outAt P
  /-- Taken as given. -/
  small : SmallLR (H P).es

/-- The memory a join keeps: outside its writes, its words 24 and 40 to 55, and its output. -/
def JoinKept (P : Nat) (p : Word) : Prop := Away P p ∧ p ≠ frameAt P 24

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
  fair : Fair cost

/-- The step allowance of a join. -/
def joinSteps (P : Nat) : Nat :=
  completeSteps P + (11 + HT3.Frames.capacity (2 * P) * (HT3.Frames.capacity (2 * P + 1) + 1) *
    turnB P + (8 * HT3.Frames.capacity P + 10))

variable {T : Leaves} {P : Nat} {H : Heap}

private theorem wideF : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem FinishedFrame.done_le {s : MachineState} {i : Nat} {v : NodeB}
    (f : FinishedFrame s i v) : v.done ≤ v.es.length :=
  f.bound.trans (Nat.min_le_right _ _)

theorem chOf_X (H : Heap) (P : Nat) (h : (H (2 * P)).done ≤ (H (2 * P)).es.length) :
    (chOf H P).X.length = (H (2 * P)).done := by
  simp only [chOf, List.length_take]; omega

theorem chOf_Y (H : Heap) (P : Nat) (h : (H (2 * P + 1)).done ≤ (H (2 * P + 1)).es.length) :
    (chOf H P).Y.length = (H (2 * P + 1)).done := by
  simp only [chOf, List.length_take]; omega

/-- The node of `batchNode` at a join, with the completion as `runB`. -/
theorem batchNode_join (hP : P < 412) (fuel : (chOf H P).X.length + (chOf H P).Y.length =
      (H (2 * P)).done + (H (2 * P + 1)).done) :
    batchNode T P H =
      runB P (chOf H P) (capAt P + (chOf H P).X.length + (chOf H P).Y.length) (H P).es (H P).s
        (H P).q >>= fun F =>
      useB P (H (2 * P)).es (H (2 * P + 1)).es F
          ((pairsB P (H (2 * P)).es (H (2 * P + 1)).es (H (2 * P)).use (H (2 * P + 1)).use).take
            (capAt P)) F [] >>= fun r =>
        pure (setH H P ⟨r.1, (H P).s, (H P).q, F.length, loneB r.1 r.2⟩) := by
  rw [batchNode, if_neg (by omega)]
  simp only [runB, chOf, List.take_append_drop]
  rw [show capAt P + (H (2 * P)).done + (H (2 * P + 1)).done =
    capAt P + ((H (2 * P)).es.take (H (2 * P)).done).length +
      ((H (2 * P + 1)).es.take (H (2 * P + 1)).done).length by
    simp only [chOf] at fuel; omega]

/-- The children of `JoinPre` as `Kid`s at a later state that kept their memory. -/
theorem JoinPre.kids (hP : 2 ≤ P) (hP2 : P < 412) {s u : MachineState}
    (h : JoinPre b T P H s)
    (same : ∀ p, ¬ Writes P (capAt P) p → p ≠ frameAt P 24 → u.getMem p = s.getMem p) :
    Kid u (2 * P) (H (2 * P)).es (lrOf (2 * P)) (cOf (2 * P)) (H (2 * P)).use ∧
      Kid u (2 * P + 1) (H (2 * P + 1)).es (lrOf (2 * P + 1)) (cOf (2 * P + 1))
        (H (2 * P + 1)).use := by
  have P8 : P < 824 := by omega
  have keep (i : Nat) (hi : i = 2 * P ∨ i = 2 * P + 1) (v : NodeB) (f : FinishedFrame s i v) :
      FinishedFrame u i v := by
    have i8 : i < 824 := by omega
    have ne : i ≠ P := by omega
    refine f.keep i8 (fun off ho => same _ ?_ ?_) (fun p hp => same p ?_ ?_)
    · rintro (⟨a1, a2⟩ | e | ⟨a1, a2⟩)
      · rw [frame_nat i8 (by omega)] at a2; omega
      · have := congrArg BitVec.toNat e
        rw [frame_nat i8 (by omega), addr_nat' P8] at this; omega
      · rw [frame_nat i8 (by omega)] at a1 a2
        have := (wideF P P8).1
        omega
    · exact frame_ne i8 P8 (by omega) (by decide) (Or.inl ne)
    · rintro (⟨a1, a2⟩ | e | ⟨a1, a2⟩)
      · have := (wideF i i8).1; omega
      · have := congrArg BitVec.toNat e
        rw [addr_nat' P8] at this
        have := (wideF i i8).1
        omega
      · have := wide_mono (show P < i by omega) i8
        have := capAt_le hP
        omega
    · intro e
      have := congrArg BitVec.toNat e
      rw [frame_nat P8 (by decide)] at this
      have := (wideF i i8).1
      omega
  exact ⟨(keep _ (.inl rfl) _ h.left).kid, (keep _ (.inr rfl) _ h.right).kid⟩

/-- The combine of a join from 300 through its filter, relative to the state at 300. -/
structure JoinStep (b : Word) (T : Leaves) (P : Nat) (F : List Ent) (u t : MachineState)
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
  fair : Fair cost

theorem join_step (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {u : MachineState}
    {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
    (pc : u.pc = TopCombine.loc b 300) (h : JoinAt1 T P F le re lx ly cx cy Lu Ru u) :
    SimRun im u (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      (11 + turns Lu Ru 0 0 * turnB P + (8 * HT3.Frames.capacity P + 10))
      (fun t r cost => JoinStep b T P F u t r cost) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  refine (use_entry1 c hP hP2 pc h).then_steps_var fun v r c1 eo _ => ?_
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
    Fair.add eo.fair (fair_steps run)⟩
  have w := hp
  obtain ⟨-, w1, w2⟩ := w
  exact (done.mem p (by omega) w2).trans (eo.mem p hp)

private theorem half_keep {u s : MachineState} {p : Word} (e : u.getMem p = s.getMem p)
    (k : Nat) : half u p k = half s p k := by
  rw [half, e, ← half]

def joinSteps2 (P : Nat) : Nat :=
  completeSteps P + (11 + (8 * (HT3.Frames.capacity (2 * P) *
    (HT3.Frames.capacity (2 * P + 1) + 1)) + hitB P * HT3.Frames.capacity P) +
    (8 * HT3.Frames.capacity P + 10))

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
  fair : Fair cost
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
    Fair.add eo.fair (fair_steps run), ?_⟩
  swap
  · have := eo.comb.size
    simp only [ExecCost.add]
    omega
  have w := hp
  obtain ⟨-, w1, w2⟩ := w
  exact (done.mem p (by omega) w2).trans (eo.mem p hp)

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
  refine (sim_bind_flat run1 (m₂ := 11 + (8 * turns (H (2 * P)).use (H (2 * P + 1)).use 0 0 +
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
  refine sim_bind_flat (m₂ := 0) (join_step2 c hP hP2 lo.pc ja) fun t r c2 js _ => ?_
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
  · simpa only [ExecCost.add, Nat.add_zero] using Fair.add fair1 (Fair.add js.fair fair_zero)
  · have := js.blocks
    have e : capAt P = HT3.Frames.capacity P := (capacity_eq hP).symm
    simp only [ExecCost.add]
    omega

private theorem pairSteps2_le : ∀ P, P < 412 → 2 ≤ P →
    8 * (HT3.Frames.capacity (2 * P) * (HT3.Frames.capacity (2 * P + 1) + 1)) +
      hitB P * HT3.Frames.capacity P ≤
    HT3.Frames.capacity (2 * P) * (HT3.Frames.capacity (2 * P + 1) + 1) * turnB P := by
  decide +kernel

theorem join_batch (c : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412) {s : MachineState}
    (h : JoinPre b T P H s) :
    SimRun im s (batchNode T P H) (joinSteps P)
      (fun u H' cost => JoinBatchOut b T P s u H' cost ∧ Completed H P H') := by
  have hle := pairSteps2_le P hP2 hP
  exact (join_batch2 c hP hP2 h).conseq (by unfold joinSteps2 joinSteps; omega)
    fun _ _ _ hq _ => ⟨hq.1.1, hq.2⟩

end Alias29.U2752.Top.Mem
