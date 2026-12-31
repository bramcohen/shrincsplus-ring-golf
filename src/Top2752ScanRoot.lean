import SignLogCapMeterNext2752
import TopReturn2752

/-!
# The first pass at the root

Status: proves the first pass of the HT3 scan from the root's seek to the offer, or through
`batch` back to seek in recovery mode; not shown: the leaf phase that reaches the start state
(`At` at frame 1) and the recovery that follows.

Definitions. `RootOut b T s t o`: the run kept `Ctx`, the registers outside `visitRegs` and the
words outside the two root subtrees and frame 1's STEP/CUR word. On `.picked a c` the machine is
at the offer label in the terminal state `TopCall.Terminal b t (some (a.val, c.val))` with both
values cut to 128 bits. On `.retry x` the machine has passed `batch` (x4 := x28, x7 := 1) and is
back at seek; the state `u` just before `batch` has `Ctx`, both children represented and x26 = 1
exactly when a list of the tree has a repeated value, and differs from the final state only in
pc, x4 and x7.

Statement (`root_run`). For the HT3 blocks and the call code at `b`, from `At` at frame 1 with
the root shapes, no twins elsewhere and any half `x`, the machine simulates
`fillP 1 … (cap₂ + cap₃) x >>= pure ∘ decide1 ∘ Prod.snd` within `rootBound` steps, with a
`Fair` cost and `RootOut`. `first_priced` also bounds the block count of `firstPass T`
from the initial half at 59,570. `first_run` projects out the original interface.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

variable {im : Image} {b : Word}

/-! ### Two branches -/

theorem full_pc (b : Word) : loc (TopCombine.loc b 141) 159 = TopCombine.loc b 300 := by
  rw [loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off, BitVec.add_assoc]; rfl

theorem batch_pc (b : Word) : b + 0x4b4 = TopBatch.atPC (TopCombine.loc b 300) 1 := by
  rw [TopBatch.atPC, TopCombine.loc, TopCombine.off, BitVec.add_assoc]
  exact congrArg (b + ·) (by decide)

theorem root_offer {s : MachineState} (c : HT3.Matched.Blocks im b)
    (pc : s.pc = TopCombine.loc b 240) (e : s.getReg .x4 = s.getReg .x6) :
    Steps im s 1 1 (s.setPC (b + 0x5c0)) := by
  have pc' : s.pc = TopCombine.loc b 206 + BitVec.ofNat 64 (4 * 34) := by
    rw [pc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off, BitVec.add_assoc]; rfl
  have op : fetch im s = some (.base (.BEQ .x4 .x6 512)) :=
    (CodeAt.fetch_at c.hash 34 _ rfl s pc').trans rfl
  have step : ordinaryStep s (.base (.BEQ .x4 .x6 512)) = some (s.setPC (b + 0x5c0)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, e,
      beq_self_eq_true, pc', TopCombine.loc, TopCombine.off, BitVec.add_assoc]
    rfl
  exact (Steps.step op step (Steps.refl _)).of_eq rfl rfl

/-! ### The root shapes -/

theorem shape_top : ∀ f j, (shape f j).top = j
  | 0, _ => rfl
  | f + 1, j => by
    unfold shape
    split <;> rfl

theorem wf_shape : ∀ f j, 2 ≤ j → j < 824 → 412 ≤ j * 2 ^ f → Wf (shape f j)
  | 0, j, _, h8, hf => by
    simp only [pow_zero, Nat.mul_one] at hf
    exact ⟨hf, h8⟩
  | f + 1, j, h2, h8, hf => by
    unfold shape
    split
    · rename_i hj
      have e : j * 2 ^ (f + 1) = 2 * j * 2 ^ f := by ring
      rw [e] at hf
      have hf' : 412 ≤ (2 * j + 1) * 2 ^ f :=
        le_trans hf (Nat.mul_le_mul_right _ (by omega))
      exact ⟨h2, hj, shape_top _ _, shape_top _ _,
        wf_shape f (2 * j) (by omega) (by omega) hf,
        wf_shape f (2 * j + 1) (by omega) (by omega) hf'⟩
    · exact ⟨by omega, h8⟩

theorem mem_shape : ∀ f j i, i ∈ (shape f j).nodes → ∃ k, i / 2 ^ k = j
  | 0, j, i, h => by
    simp only [shape, Shape.nodes, List.mem_singleton] at h
    exact ⟨0, by simp [h]⟩
  | f + 1, j, i, h => by
    unfold shape at h
    split at h
    · simp only [Shape.nodes, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := mem_shape f (2 * j) i h
        exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]; omega⟩
      · obtain ⟨k, hk⟩ := mem_shape f (2 * j + 1) i h
        exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]; omega⟩
    · simp only [Shape.nodes, List.mem_singleton] at h
      exact ⟨0, by simp [h]⟩

theorem two_le_pow (d : Nat) : 2 ≤ 2 ^ (d + 1) := by
  have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega

theorem not_both {j a c i : Nat} (hj : 1 ≤ j) (ha : i / 2 ^ a = 2 * j)
    (hc : i / 2 ^ c = 2 * j + 1) : False := by
  rcases le_total a c with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, ha] at hc
    cases d with
    | zero => simp at hc
    | succ d =>
      have := Nat.div_le_div_left (a := 2 * j) (two_le_pow d) (by decide)
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, hc] at ha
    cases d with
    | zero => simp at ha
    | succ d =>
      have := Nat.div_le_div_left (a := 2 * j + 1) (two_le_pow d) (by decide)
      omega

theorem nodup_shape : ∀ f j, 1 ≤ j → (shape f j).nodes.Nodup
  | 0, j, _ => by simp [shape, Shape.nodes]
  | f + 1, j, hj => by
    unfold shape
    split
    · rw [Shape.nodes, List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, nodup_shape f _ (by omega), nodup_shape f _ (by omega),
        fun a ha c hc e => ?_⟩
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨k, hk⟩ := mem_shape f _ _ h
          have := Nat.div_le_self j (2 ^ k); omega
        · obtain ⟨k, hk⟩ := mem_shape f _ _ h
          have := Nat.div_le_self j (2 ^ k); omega
      · subst e
        obtain ⟨k, hk⟩ := mem_shape f _ _ ha
        obtain ⟨k', hk'⟩ := mem_shape f _ _ hc
        exact not_both hj hk hk'
    · simp [Shape.nodes]

theorem root_nodup : (Shape.join 1 rootShapes.1 rootShapes.2).nodes.Nodup := by
  have h := nodup_shape 10 1 le_rfl
  rw [shape, if_pos (by decide)] at h
  exact h

theorem root_kids : Kids 1 rootShapes.1 rootShapes.2 := by
  have nd := root_nodup
  rw [Shape.nodes, List.nodup_cons, List.nodup_append] at nd
  obtain ⟨ni, -, -, dis⟩ := nd
  exact ⟨le_rfl, by decide, wf_shape 9 2 (by decide) (by decide) (by decide),
    wf_shape 9 3 (by decide) (by decide) (by decide), shape_top 9 2, shape_top 9 3,
    fun h => ni (List.mem_append_left _ h), fun h => ni (List.mem_append_right _ h),
    fun i hl hr => dis i hl i hr rfl⟩

theorem root_nodes : rootShapes.1.nodes.Nodup ∧ rootShapes.2.nodes.Nodup := by
  have nd := root_nodup
  rw [Shape.nodes, List.nodup_cons, List.nodup_append] at nd
  exact ⟨nd.2.1, nd.2.2.1⟩

/-! ### The selected pair -/

private theorem aligned : ∀ i, i < 824 → (lists i).toNat % 8 = 0 ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem fits_slot {j i : Nat} (hj : j < 824) (hi : i < HT3.Frames.capacity j) :
    TopCall.Fits (slotAt j i) := by
  obtain ⟨al, bd⟩ := aligned j hj
  have e := slot_toNat (j := j) (i := i) (by omega)
  exact TopCall.fits_of_bounds (by rw [e]; omega) (by rw [e]; unfold MEMORY_BYTES; omega)

theorem cut (v : FieldTree.Node) : nodeLo1 v ++ nodeLo0 v = v.setWidth 128 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_append, BitVec.getElem_setWidth]
  unfold nodeLo0 nodeLo1
  split
  · rw [BitVec.getElem_extractLsb']
    simp
  · rw [BitVec.getElem_extractLsb']
    congr 1
    omega

theorem node_slot {m : MachineState} {r : Reg} {p : Word} {md l rr tw : Nat} {e : Ent}
    (hr : m.getReg r = p) (h : Slot m p md e l rr tw) : TopCall.node m r = e.v.setWidth 128 := by
  rw [TopCall.node, hr, h.lo, h.hi, cut]

/-! ### The run -/

def RootOut (b : Word) (T : Leaves) (s t : MachineState) : Outcome → Prop
  | .picked a c => Ctx t T ∧ RegsPreserved visitRegs s t ∧
      (∀ p, ¬ Touch rootShapes.1 p → ¬ Touch rootShapes.2 p → p ≠ frameAt 1 24 →
        t.getMem p = s.getMem p) ∧
      TopCall.Terminal b t (some (a.val.setWidth 128, c.val.setWidth 128))
  | .retry x => t.pc = TopBatch.seek (TopCombine.loc b 300) ∧ t.getReg .x7 = 1 ∧
      ∃ u, Ctx u T ∧ RegsPreserved visitRegs s u ∧
      (∀ p, ¬ Touch rootShapes.1 p → ¬ Touch rootShapes.2 p → p ≠ frameAt 1 24 →
        u.getMem p = s.getMem p) ∧
      Rep u rootShapes.1 x.l ∧ Rep u rootShapes.2 x.r ∧
      u.getReg .x26 = twinWord (x.l.twins || x.r.twins) ∧
      t.getReg .x4 = u.getReg .x28 ∧ RegsPreserved [.x4, .x7] u t ∧ ∀ p, t.getMem p = u.getMem p

/-- Maximum first-pass price over the two root subtrees, plus the six-step exit. -/
def rootBound : Nat := 2027799506

theorem ctx_pc {m : MachineState} {T : Leaves} (p : Word) (h : Ctx m T) : Ctx (m.setPC p) T :=
  Ctx.keep (S := .tip 412) ⟨le_rfl, by decide⟩ h
    (fun r _ => by rw [MachineState.getReg_setPC]) (fun q _ => by rw [MachineState.getMem_setPC])
    (by rw [MachineState.getMem_setPC]; exact h.tree)

theorem regs_pc {m t : MachineState} (p : Word) (h : RegsPreserved visitRegs m t) :
    RegsPreserved visitRegs m (t.setPC p) :=
  fun r hr => by rw [MachineState.getReg_setPC]; exact h r hr

theorem rep_pc {m : MachineState} {S : Shape} {st : St} (p : Word) (h : Rep m S st) :
    Rep (m.setPC p) S st :=
  Rep.congr S st (fun q _ => by rw [MachineState.getMem_setPC]) h

theorem node_pc (m : MachineState) (p : Word) (r : Reg) :
    TopCall.node (m.setPC p) r = TopCall.node m r := by
  unfold TopCall.node; simp only [MachineState.getReg_setPC, MachineState.getMem_setPC]

theorem root_priced (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState} {x : Half}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s x) :
    SimRun im s (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
        (rootShapes.1.cap + rootShapes.2.cap) x >>= fun y => pure (decide1 y.2)) rootBound
      (fun t o c => RootOut b T s t o ∧ Fair c ∧ c.blocks ≤ 59570) := by
  have k := root_kids
  have vl := visit_priced c T _ k.wl root_nodes.1
  have vr := visit_priced c T _ k.wr root_nodes.2
  rw [← fillP_succ T 1 rootShapes.1 rootShapes.2 _ x (by unfold room; omega)]
  have fr := fill_run c.scan k vl vr a (f := rootShapes.1.cap + rootShapes.2.cap)
    (by unfold room; omega)
  refine (SimRun.bind fr (P₂ := fun _ _ _ t o c => RootOut b T s t o ∧ Fair c ∧ c.blocks = 0)
    (m₂ := 6) ?_).conseq (rootV_tight x) ?_
  · rintro t ⟨yb, y⟩ c₁ ⟨h, -⟩ _
    have keep (p : Word) : (t.setPC p).getMem = t.getMem := rfl
    cases yb
    · obtain ⟨tpc, -, qn⟩ := h.miss rfl
      have d : decide1 y = .retry y := by unfold decide1; dsimp only at qn; rw [qn]
      dsimp only
      rw [d]
      obtain ⟨w, run, wpc, w4, w7, keepW, memW⟩ :=
        TopBatch.full c.batch.batch (tpc.trans (full_pc b)) h.ctx.mode
      refine (SimRun.of_steps_val _ run).conseq (by omega) ?_
      rintro u o cost ⟨rfl, rfl, rfl⟩ -
      refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_, w4, keepW, getMem_of_mem memW⟩,
        fair_steps run, rfl⟩
      rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl
    · obtain ⟨p, q', hq, tpc, t4, t17, t18, p1, p2, -⟩ := h.hit rfl
      dsimp only at hq p1 p2
      have off := root_offer c (tpc.trans (loc99 b).symm) (t4.trans h.ctx.root.symm)
      dsimp only
      by_cases tw : (y.l.twins || y.r.twins) = true
      · have d : decide1 y = .retry y := by unfold decide1; rw [hq]; simp only [tw, if_true]
        rw [d]
        set u := t.setPC (b + 0x5c0) with hu
        have x26 : u.getReg .x26 = 1 := by
          rw [hu, MachineState.getReg_setPC, h.twins, tw]; rfl
        have x7 : u.getReg .x7 = 0 := by rw [hu, MachineState.getReg_setPC]; exact h.ctx.mode
        have oc : TopCall.offerCost u = 2 := by unfold TopCall.offerCost; rw [if_pos x7]
        have op : TopCall.offerPC b u = b + 0x4b4 := by
          unfold TopCall.offerPC; rw [if_pos ⟨x7, by rw [x26]; decide⟩]
        have run2 := rc.offer (s := u) rfl
        rw [oc, op] at run2
        obtain ⟨w, run3, wpc, w4, w7, keepW, memW⟩ :=
          TopBatch.restart c.batch.batch (s := u.setPC (b + 0x4b4)) (batch_pc b)
        have run := (off.trans run2).trans run3
        refine (SimRun.of_steps_val _ run).conseq (by omega) ?_
        rintro v o cost ⟨rfl, rfl, rfl⟩ -
        refine ⟨⟨wpc, w7, t, h.ctx, h.regs, h.mem, h.left, h.right, ?_,
          by rw [w4, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun r hr => by rw [keepW r hr, MachineState.getReg_setPC, hu, MachineState.getReg_setPC],
          fun p => by rw [getMem_of_mem memW p, MachineState.getMem_setPC, hu,
            MachineState.getMem_setPC]⟩, fair_steps run, rfl⟩
        rw [h.twins]; cases y.l.twins <;> cases y.r.twins <;> rfl
      · have tf : (y.l.twins || y.r.twins) = false := Bool.eq_false_iff.mpr tw
        have d : decide1 y = .picked (pick rootShapes.1 y.l p.1) (pick rootShapes.2 y.r p.2) := by
          unfold decide1; rw [hq]; simp only [tf, Bool.false_eq_true, if_false]
        rw [d]
        refine (SimRun.of_steps_val _ off).conseq (by omega) ?_
        rintro w o cost ⟨rfl, rfl, rfl⟩ -
        obtain ⟨_, nX⟩ := rep_node rootShapes.1 y.l h.left
        obtain ⟨_, nY⟩ := rep_node rootShapes.2 y.r h.right
        rw [k.tl] at nX
        rw [k.tr] at nY
        have bX := nX.bound
        have bY := nY.bound
        have cX := cap_top rootShapes.1 k.wl
        have cY := cap_top rootShapes.2 k.wr
        rw [k.tl] at cX
        rw [k.tr] at cY
        have eX : y.l.at' p.1 = y.l.es[p.1].v := by
          unfold St.at'; rw [List.getD_eq_getElem _ _ p1]
        have eY : y.r.at' p.2 = y.r.es[p.2].v := by
          unfold St.at'; rw [List.getD_eq_getElem _ _ p2]
        have x26 : t.getReg .x26 = 0 := by rw [h.twins, tf]; rfl
        refine ⟨⟨ctx_pc _ h.ctx, regs_pc _ h.regs,
          fun p a b c => by rw [MachineState.getMem_setPC]; exact h.mem p a b c,
          rfl, fun ⟨_, h'⟩ => h' (by rw [MachineState.getReg_setPC]; exact x26), ?_, ?_, ?_⟩,
          fair_steps off, rfl⟩
        · rw [MachineState.getReg_setPC, t17]; exact fits_slot (by decide) (by omega)
        · rw [MachineState.getReg_setPC, t18]; exact fits_slot (by decide) (by omega)
        · rw [TopCall.pair, node_pc, node_pc, node_slot t17 (nX.slots p.1 p1),
            node_slot t18 (nY.slots p.2 p2), pick_val, pick_val, eX, eY]
  · rintro u o cost ⟨t, a', c₁, c₂, ⟨-, f1, hq, -⟩, -, ⟨hh, f2, zero⟩, -, e⟩ -
    rw [e]
    exact ⟨hh, f1.add f2, by simp only [ExecCost.add, zero, Nat.add_zero]; exact hq.trans (rootQ_le x)⟩

theorem root_run (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState} {x : Half}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s x) :
    SimRun im s (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
        (rootShapes.1.cap + rootShapes.2.cap) x >>= fun y => pure (decide1 y.2)) rootBound
      (fun t o c => RootOut b T s t o ∧ Fair c) :=
  (root_priced c rc T a).conseq le_rfl (fun _ _ _ h _ => ⟨h.1, h.2.1⟩)

/-- Both first-pass exits meet the same uniform step and block bounds. -/
theorem first_priced (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
      ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) :
    SimRun im s (firstPass T) rootBound
      (fun t o c => RootOut b T s t o ∧ Fair c ∧ c.blocks ≤ 59570) :=
  root_priced c rc T a

/-- `firstPass` from the initial half. -/
theorem first_run (c : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) (T : Leaves)
    {s : MachineState}
    (a : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
      ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) :
    SimRun im s (firstPass T) rootBound (fun t o c => RootOut b T s t o ∧ Fair c) :=
  root_run c rc T a

#print axioms root_priced
#print axioms first_priced
#print axioms root_run
#print axioms first_run

end Alias29.U2752.Top.Mem
