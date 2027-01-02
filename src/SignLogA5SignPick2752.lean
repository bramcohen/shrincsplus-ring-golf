import SignLogA5SimClose2752
import Top2752InitialSeek
import Top2752ScanRetry
import HT3Coeff2752
import Top2752ScanDown
import Top2752ScanRetryField

namespace Alias29.U2752.Top.Mem
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.HT3.Frames (addr)
open SignerLog.HT3Clear (restricted)
open SignerLog.HT3Walk (liveCall liveBlocks)
def sign_seekAt (ls : List Leaf) (z : MachineState) : Prop :=
  At (TopCombine.loc 0x5808 141) (triples ls) 1 rootShapes.1 rootShapes.2 false z
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩ ∧ TopCall.Saved z 0x1010

def sign_passAt (T : Leaves) (o : Outcome) (w : MachineState) : Prop :=
  (∃ s, RootOut 0x5808 T s w o) ∧ TopCall.Saved w 0x1010

theorem sign_saved_out {T : Leaves} {s t : MachineState} {o : Outcome} (sv : TopCall.Saved s 0x1010)
    (h : RootOut 0x5808 T s t o) : TopCall.Saved t 0x1010 := by
  have wl := root_kids.wl
  have wr := root_kids.wr
  cases o with
  | picked a c =>
    obtain ⟨-, regs, mem, -⟩ := h
    exact ⟨(regs .x3 (by decide)).trans sv.ctrl,
      (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame).trans sv.link⟩
  | retry x =>
    obtain ⟨-, -, u, -, regs, mem, -, -, -, -, keep, same⟩ := h
    exact ⟨((keep .x3 (by decide)).trans (regs .x3 (by decide))).trans sv.ctrl,
      ((same _).trans (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame)).trans sv.link⟩

variable {s t : MachineState} {i j off : Nat} {T : Leaves} {x : Half}
private theorem sign_output_ne (hi : i < 824) (hj : j < 824) (ho : off = 48 ∨ off = 56) :
    frameAt i off ≠ frameAt j 24 := by
  intro e
  have eq := congrArg BitVec.toNat e
  rw [frame_nat hi (by omega), frame_nat hj (by decide)] at eq
  omega
def sign_retrySeek (ls : List Leaf) (s : MachineState) : Prop :=
  sign_seekAt ls s ∧ s.getReg .x28 = addr 823 ∧ ∀ i, 1 ≤ i → i < 824 → OutputStart s i

structure SignRetryAt (T : Leaves) (x : Half) (t : MachineState) : Prop where
  pass : sign_passAt T (.retry x) t
  pc : t.pc = TopCombine.loc 0x5808 141
  frame : t.getReg .x4 = addr 823
  mode : t.getReg .x7 = 1
  last : t.getReg .x28 = addr 823
  env : Env t T 823
  pending : PendingOutputs t 823
  left : Rep t rootShapes.1 x.l
  right : Rep t rootShapes.2 x.r
  twins : t.getReg .x26 = twinWord (x.l.twins || x.r.twins)

theorem SignRetryAt.saved (h : SignRetryAt T x t) : TopCall.Saved t 0x1010 := h.pass.2

def sign_retryPass (T : Leaves) : Outcome → MachineState → Prop
  | .picked a c, t => sign_passAt T (.picked a c) t
  | .retry x, t => SignRetryAt T x t




theorem RootOut.sign_retryAt (ro : RootOut 0x5808 T s t (.retry x))
    (sv : TopCall.Saved s 0x1010) (last : s.getReg .x28 = addr 823)
    (outs : ∀ i, 1 ≤ i → i < 824 → OutputStart s i) : SignRetryAt T x t := by
  have pass : sign_passAt T (.retry x) t := ⟨⟨s, ro⟩, sign_saved_out sv ro⟩
  obtain ⟨pc, mode, u, ctx, regs, mem, left, right, twins, frame, keep, same⟩ := ro
  have lastU := (regs .x28 (by decide)).trans last
  have ready (i : Nat) (lo : 1 ≤ i) (hi : i < 824) : OutputStart u i := by
    have held (off : Nat) (ho : off = 48 ∨ off = 56) :=
      mem (frameAt i off) (output_untouched root_kids.wl hi ho)
        (output_untouched root_kids.wr hi ho) (sign_output_ne hi (by decide) ho)
    exact (outs i lo hi).copy (held 48 (.inl rfl)) (held 56 (.inr rfl))
  have before := ctx.env fun i lo hi => (ready i lo hi).1
  exact ⟨pass, pc.trans (seek_pc _), frame.trans lastU, mode,
    (keep .x28 (by decide)).trans lastU,
    before.keep le_rfl (RegsPreserved.ports keep (by decide))
      (fun p _ _ => same p) (fun _ _ _ _ _ _ => same _) ((same _).trans ctx.tree),
    fun i lo hi => (ready i lo (by omega)).copy (same _) (same _),
    Rep.congr _ _ (fun p _ => same p) left, Rep.congr _ _ (fun p _ => same p) right,
    (keep .x26 (by decide)).trans twins⟩



theorem sign_first_retry_field (ls : List Leaf) (s : MachineState) (h : sign_retrySeek ls s) :
    SimRun restricted s (firstPass (triples ls)) rootBound (fun t o c =>
      c.blocks ≤ rootBound ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        sign_retryPass (triples ls) o t) := by
  obtain ⟨seek, last, outs⟩ := h
  refine (first_run liveBlocks liveCall (triples ls) seek.1).conseq le_rfl ?_
  rintro t o c ⟨ro, fair⟩ steps
  refine ⟨by have := fair.2; omega, by have := fair.1; omega, ?_⟩
  cases o with
  | picked a c => exact ⟨⟨s, ro⟩, sign_saved_out seek.2 ro⟩
  | retry x => exact ro.sign_retryAt seek.2 last outs
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.HT3Clear (restricted restrict_code)
open SignerLog.HT3Walk (liveCall)
private theorem sign_init_twins : ∀ S : Shape, (St.init S).twins = false
  | .tip _ => rfl
  | .join _ l r => by
    rw [St.init, St.twins, sign_init_twins l, sign_init_twins r]
    rfl


theorem sign_initial_seek {s : MachineState} (ls : List Leaf)
    (pc : s.pc = 0x5818) (link : s.getMem 0xb2000 = 0x1010) (index : s.getMem 0xb2008 = 0)
    (leaves : ∀ i, i < 412 → Signer.HT3Marks.Triple s i ((triples ls).getD i default)) :
    ∃ z k c, Steps restricted s k c z ∧ k ≤ c ∧ c ≤ 60924 ∧ sign_retrySeek ls z := by
  obtain ⟨u, setup, p⟩ := liveCall.ports pc
  obtain ⟨z, k, c, install, kc, limit, e⟩ := HT3.Frames.run
    (restrict_code HT3.Frames.signer_at (by decide) (by decide)) p.pc
  have fields := e.heap.readback
  have ports : TopHash.Ports z :=
    ⟨(e.kept .x5 (by decide)).trans p.mode, (e.kept .x10 (by decide)).trans p.src,
      (e.kept .x11 (by decide)).trans p.size, (e.kept .x12 (by decide)).trans p.dst, e.radix⟩
  have same : ∀ a : Word, 0x2060 ≤ a.toNat → a.toNat < 0x92000 → z.getMem a = s.getMem a := by
    intro a lo hi
    exact (e.heap.outside a (.inl (by unfold HT3.Frames.base; omega))).trans
      (p.frame a (by rintro rfl; exact absurd hi (by decide))
        (by rintro rfl; exact absurd lo (by decide)))
  have ctx : Ctx z (triples ls) := by
    refine ⟨ports, e.start, e.batch, (e.heap.outside _ (by decide)).trans (p.packet.trans index),
      fun i lo hi => static_of_fields hi (fields i lo hi), ?_⟩
    intro j lo hi
    have small := leafOf_lt lo hi
    exact leaf_keep small same (leaves _ small)
  have sv := p.saved link
  have saved : TopCall.Saved z 0x1010 :=
    ⟨(e.kept .x3 (by decide)).trans sv.ctrl, (e.heap.outside _ (by decide)).trans sv.link⟩
  have rep (S : Shape) (w : Wf S) : Rep z S (St.init S) := by
    apply Rep.init
    intro i hi
    obtain ⟨lo, hi'⟩ := wf_nodes S w i hi
    exact fields_words hi' (fields i (by omega) hi')
  have root := fields_words (by decide : 1 < 824) (fields 1 le_rfl (by decide))
  have cursor (l r : Shape) : Cursor z 1 (St.init l) (St.init r) 0 [] :=
    ⟨by rw [init_es]; rfl, by rw [init_es]; rfl, .inl ⟨root.cur, rfl, root.step⟩⟩
  have twins (l r : Shape) :
      z.getReg .x26 = twinWord ((St.init l).twins || (St.init r).twins || false) := by
    rw [sign_init_twins, sign_init_twins]
    exact e.saved
  exact ⟨z, _, _, setup.trans install, by omega, by omega,
    ⟨⟨e.pc, e.root, ctx, rep _ root_kids.wl, rep _ root_kids.wr, cursor _ _, twins _ _,
      .inl rfl⟩, saved⟩, e.last, fun i lo hi => output_of_fields hi (fields i lo hi)⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.HT3.Frames (addr capacity)
open SignerLog.HT3Clear (restricted)
open SignerLog.HT3Walk (liveBlocks)
variable {im : Image} {b : Word}

theorem sign_bind_flat {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun im s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun im t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun im s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

structure SignDownAt (b : Word) (T : Leaves) (A H : Heap) (j : Nat) (m : MachineState) : Prop where
  pc : m.pc = TopCombine.loc b 141
  frame : m.getReg .x4 = addr j
  mode : m.getReg .x7 = 1
  env : Env m T j
  desc : Descending m A H j
  fin : FinishedFrames m H j
  pend : PendingOutputs m j
  saved : TopCall.Saved m 0x1010
  small : ∀ i, SmallLR (A i).es

structure SignRootAt (b : Word) (T : Leaves) (A H : Heap) (t : MachineState) : Prop where
  pc : t.pc = TopBatch.combine (TopCombine.loc b 300)
  frame : t.getReg .x4 = addr 1
  mode : t.getReg .x7 = 2
  env : Env t T 1
  desc : Descending t A H 1
  fin : FinishedFrames t H 1
  pend : PendingOutputs t 1
  saved : TopCall.Saved t 0x1010

variable {T : Leaves} {A H : Heap} {j : Nat}

theorem sign_down_tip (c : HT3.Matched.Blocks im b) (hj : 412 ≤ j) (hi : j < 824) {m : MachineState}
    (h : SignDownAt b T A H j m) :
    SimRun im m (batchNode T j H) 645 (fun t H' cost => SignDownAt b T A H' (j - 1) t ∧ Fair cost ∧
      cost.blocks ≤ 5) := by
  refine ((tip_batch_counted c T hj hi H h.pc h.frame h.mode h.env (h.desc.tip hj)).inv
    (batchNode_completed T j H)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨done, fair, blk, comp, out⟩, ch⟩ -
  have desc := done.descending hj hi h.desc ch
  have fin := done.finished hj hi comp out h.fin
  obtain ⟨saved, -, pend⟩ := done.preserved hj hi h.saved h.pend
  obtain ⟨_, -, -, pc, x4, x7, env, -⟩ := done
  exact ⟨⟨pc, x4, x7, env, desc, fin, pend, saved, h.small⟩, fair, by omega⟩


theorem SignDownAt.pre (lo : 2 ≤ j) (hj : j < 412) {m : MachineState} (h : SignDownAt b T A H j m) :
    JoinPre b T j H m := by
  have j8 : j < 824 := by omega
  obtain ⟨node, cursor, draws⟩ := h.desc.join lo hj
  have fl := h.fin (2 * j) (by omega) (by omega)
  have fr := h.fin (2 * j + 1) (by omega) (by omega)
  have xl := chOf_X H j fl.done_le
  have yl := chOf_Y H j fr.done_le
  obtain ⟨o1, o2, o3⟩ := h.pend j (by omega) le_rfl
  have held : HeldW T j (chOf H j) m (H j).es := by
    refine ⟨h.env, node, ?_, ?_, ?_, ?_, fl.kid.cap, fr.kid.cap, ?_, ?_⟩
    · show Node m (2 * j) ((H (2 * j)).es.take _ ++ (H (2 * j)).es.drop _) _ _
      rw [List.take_append_drop]
      exact fl.kid.node
    · show Node m (2 * j + 1) ((H (2 * j + 1)).es.take _ ++ (H (2 * j + 1)).es.drop _) _ _
      rw [List.take_append_drop]
      exact fr.kid.node
    · rw [xl]; exact fl.complete
    · rw [yl]; exact fr.complete
    · rw [xl]; exact fl.bound.trans (Nat.min_le_left _ _)
    · rw [yl]; exact fr.bound.trans (Nat.min_le_left _ _)
  refine ⟨h.pc, h.frame, h.mode, held, cursor, by rw [xl, yl]; exact draws, fl, fr, ?_, ?_, ?_,
    (h.desc.pending j lo le_rfl).1 ▸ h.small j⟩
  · rw [frame_read m j8 (show 48 < 64 by decide) rfl 0 (by decide) (by omega)]; exact o1
  · rw [frame_read m j8 (show 56 < 64 by decide) rfl 0 (by decide) (by omega)]; exact o3
  · rw [frame_read m j8 (show 48 < 64 by decide) rfl 1 (by decide) (by omega)]; exact o2


theorem JoinBatchOut.signNext (lo : 2 ≤ j) (hj : j < 412) {m t : MachineState} {H' : Heap}
    {cost : ExecCost} (h : SignDownAt b T A H j m) (jo : JoinBatchOut b T j m t H' cost)
    (ch : Completed H j H') :
    Descending t A H' (j - 1) ∧ FinishedFrames t H' (j - 1) ∧ PendingOutputs t (j - 1) ∧
      TopCall.Saved t 0x1010 := by
  have j8 : j < 824 := by omega
  refine ⟨h.desc.advance lo ch fun k hk kj p hp => jo.mem p (kept_own lo hj hk kj hp),
    h.fin.advance jo.fin (fun i a _ => ch.other i (by omega))
      (fun i above hi off ho => jo.mem _ (kept_frame lo hj hi (by omega) ho))
      (fun p hp => jo.mem p (kept_high lo hj hp)),
    fun i first earlier => (h.pend i first (by omega)).copy
      (jo.mem _ (kept_frame lo hj (by omega) (by omega) (by decide)))
      (jo.mem _ (kept_frame lo hj (by omega) (by omega) (by decide))),
    ⟨(jo.regs .x3 (by decide)).trans h.saved.ctrl,
      (jo.mem _ (kept_link lo hj)).trans h.saved.link⟩⟩

theorem sign_down_join (c : HT3.Matched.Blocks im b) (lo : 3 ≤ j) (hj : j < 412) {m : MachineState}
    (h : SignDownAt b T A H j m) :
    SimRun im m (batchNode T j H) (joinSteps2 j)
      (fun t H' cost => SignDownAt b T A H' (j - 1) t ∧ Fair cost ∧
        cost.blocks ≤ 2 * capacity j) := by
  refine (join_batch2 c (by omega) hj (h.pre (by omega) hj)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨jo, blk⟩, ch⟩ -
  obtain ⟨desc, fin, pend, saved⟩ := jo.signNext (by omega) hj h ch
  have n2 : j ≠ 2 := by omega
  refine ⟨⟨?_, jo.frame, ?_, jo.env, desc, fin, pend, saved, h.small⟩, jo.fair, blk⟩
  · rw [jo.pc, if_neg n2, seek_pc]
  · rw [jo.mode, if_neg n2]

theorem sign_down_root (c : HT3.Matched.Blocks im b) {m : MachineState} (h : SignDownAt b T A H 2 m) :
    SimRun im m (batchNode T 2 H) (joinSteps2 2)
      (fun t H' cost => SignRootAt b T A H' t ∧ Fair cost ∧ cost.blocks ≤ 2 * capacity 2) := by
  refine (join_batch2 c le_rfl (by decide) (h.pre le_rfl (by decide))).conseq le_rfl ?_
  rintro t H' cost ⟨⟨jo, blk⟩, ch⟩ -
  obtain ⟨desc, fin, pend, saved⟩ := jo.signNext le_rfl (by decide) h ch
  refine ⟨⟨?_, jo.frame, ?_, jo.env, desc, fin, pend, saved⟩, jo.fair, blk⟩
  · rw [jo.pc, if_pos rfl]
  · rw [jo.mode, if_pos rfl]



theorem sign_down_run (c : HT3.Matched.Blocks im b) :
    ∀ n, 1 ≤ n → n + 1 < 824 → ∀ (m : MachineState) (H : Heap), SignDownAt b T A H (n + 1) m →
      SimRun im m (batchDown T n H) (downSteps n)
        (fun t H' cost => SignRootAt b T A H' t ∧ Fair cost ∧ cost.blocks ≤ downBlocks n)
  | 0, h0, _, _, _, _ => absurd h0 (by decide)
  | 1, _, _, m, H, h => by
    rw [downSteps_one, show joinSteps2 2 = joinSteps2 2 + 0 from rfl]
    refine sign_bind_flat (sign_down_root c h) fun t H' c₁ hp _ => ?_
    refine (SimRun.of_steps_val H' (Steps.refl t)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ -
    refine ⟨hp.1, by simpa only [ExecCost.add, Nat.add_zero] using hp.2.1, ?_⟩
    rw [downBlocks_one]
    simpa only [ExecCost.add, Nat.add_zero] using hp.2.2
  | n + 2, _, hn, m, H, h => by
    have ih := sign_down_run c (n + 1) (by omega) (by omega)
    rw [downSteps_succ, downBlocks_succ]
    show SimRun im m (batchNode T (n + 3) H >>= batchDown T (n + 1)) _ _
    have step : SimRun im m (batchNode T (n + 3) H) (stepAt (n + 3))
        (fun t H' cost => SignDownAt b T A H' (n + 2) t ∧ Fair cost ∧
          cost.blocks ≤ blockAt (n + 1 + 2)) := by
      unfold stepAt blockAt
      split
      · exact sign_down_tip c (by omega) (by omega) h
      · exact sign_down_join c (by omega) (by omega) h
    refine sign_bind_flat step fun t H' c₁ hp _ => (ih t H' hp.1).conseq le_rfl ?_
    rintro u H'' c₂ ⟨root, fair, blk⟩ -
    refine ⟨root, Fair.add hp.2.1 fair, ?_⟩
    have := hp.2.2
    simp only [ExecCost.add]
    omega



theorem SignRetryAt.downAt {x : Half} {s : MachineState} (h : SignRetryAt T x s)
    (idx : FirstIndices (.retry x)) :
    SignDownAt 0x5808 T (retryHeap x) (retryHeap x) 823 s :=
  ⟨h.pc, h.frame, h.mode, h.env, descending_start h.left h.right, FinishedFrames.empty s _, h.pending,
    h.saved, retry_smallLR idx⟩

theorem SignRetryAt.down {x : Half} {s : MachineState} (h : SignRetryAt T x s)
    (idx : FirstIndices (.retry x)) :
    SimRun restricted s (batchDown T 822 (retryHeap x)) (downSteps 822)
      (fun t H' cost => SignRootAt 0x5808 T (retryHeap x) H' t ∧ Fair cost ∧
        cost.blocks ≤ downBlocks 822) :=
  sign_down_run liveBlocks 822 (by decide) (by decide) s _ (h.downAt idx)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.HT3.Frames (lists capacity)
open SignerLog.HT3Clear (restricted)
open SignerLog.HT3Walk (liveBlocks)
variable {T : Leaves} {A H : Heap} {t : MachineState}

private theorem rd (s : MachineState) (n : Nat) :
    TopCombine.read s (TopBatch.w n) = TopBatch.w (TopBatch.read s n) :=
  TopBatch.word_read s n

private theorem prep_cread (s : MachineState) (p : Word) :
    TopCombine.read (TopBatch.prepared s) p = TopCombine.read s p := rfl

theorem SignRootAt.input {b : Word} (h : SignRootAt b T A H t) : RootIn t H := by
  have st := h.env.statics 1 le_rfl le_rfl (by decide)
  have f2 := h.fin 2 (by decide) (by decide)
  have f3 := h.fin 3 (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [TopCombine.child, h.frame, frame2, rd,
      frame_read t (j := 1) (by decide) (show 16 < 64 by decide) rfl 0 (by decide) rfl, st.left,
      if_pos (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, addr_nat' (by decide)]
    rfl
  · simpa using f2.kid
  · simpa using f3.kid


theorem SignRootAt.ready {b : Word} (h : SignRootAt b T A H t) :
    HT3.Root.Ready t b 0x1010 (H 2).use.length (H 3).use.length :=
  ⟨by rw [h.pc, TopBatch.combinePC], by rw [h.frame, h.env.root],
    ⟨by rw [h.frame, TopCombine.span, addr_nat' (by decide)]; decide, h.input.lists⟩, h.saved⟩
theorem sign_root_pick (h : SignRootAt 0x5808 T A H t) :
    SimRun restricted t (pure (rootPick H)) rootSteps (fun z o c =>
      TopCall.Terminal 0x5808 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧
      TopCall.Saved z 0x1010 ∧
      c.blocks = 0 ∧ Fair c) := by
  have rdy := h.ready
  have inp := h.input
  have sz2 := inp.left.size
  have sz3 := inp.right.size
  have bound : ∀ m n, m ≤ capacity 2 → n ≤ capacity 3 → (8 * n + 6) * m + 6 ≤ rootSteps := by
    intro m n hm hn
    unfold rootSteps
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hm) _
  set L := (H 2).use
  set R := (H 3).use
  let f : Nat → Nat → Bool := fun x y => agree 1 (atE (H 2).es x) (atE (H 3).es y)
  have hM : ∀ i j (hi : i < L.length) (hj : j < R.length),
      TopCombine.Match (TopBatch.prepared t) i j ↔ f L[i] R[j] = true :=
    fun i j hi hj => inp.match_iff hi hj
  have pick : rootPick H = ((pairsB 1 (H 2).es (H 3).es L R).head?).map fun p =>
      (pickH H 9 2 p.1, pickH H 9 3 p.2) := rfl
  obtain ⟨u, k, run, kb, keep, mode, exit⟩ :=
    TopBatch.combine_root liveBlocks.batch
      (rdy.pc.trans (TopBatch.combinePC _).symm) rdy.root rdy.children
  rcases exit with ⟨nr, cost, pc⟩ | ⟨i, j, pair, cost, pc⟩
  · have hn : (pairsB 1 (H 2).es (H 3).es L R).head? = Option.none :=
      pairs_none L R f fun a ha c hc => Bool.eq_false_iff.mpr fun q =>
        nr a ha c hc ((hM a c ha hc).mpr q)
    have upc : u.pc = (0x5808 : Word) + 0x5e0 := by
      rw [pc, TopBatch.miss, TopBatch.atPC, TopCombine.loc, BitVec.add_assoc]; rfl
    have sv := rdy.saved_after keep
    rw [pick, hn]
    refine (SimRun.of_steps_val _ run).conseq (kb.trans (bound _ _ (by omega) (by omega))) ?_
    rintro z o c ⟨rfl, rfl, rfl⟩ -
    exact ⟨upc, sv, rfl, fair_steps run⟩
  · have fi := pair.first
    have hi := fi.left
    have hj := fi.right
    have hh : (pairsB 1 (H 2).es (H 3).es L R).head? = some (L[i], R[j]) :=
      pairs_head L R f hi hj
        (fun a ha c hc => Bool.eq_false_iff.mpr fun q =>
          fi.rows a ha c hc ((hM a c (by omega) hc).mpr q))
        (fun c hc => Bool.eq_false_iff.mpr fun q =>
          fi.cols c hc ((hM i c hi (by omega)).mpr q))
        ((hM i j hi hj).mp fi.hit)
    rw [pick, hh]
    have ptrL := kid_ptr (by decide) inp.left hi
    have ptrR := kid_ptr (by decide) inp.right hj
    have li := inp.left.idx _ (List.getElem_mem hi)
    have rj := inp.right.idx _ (List.getElem_mem hj)
    have bl := inp.left.node.bound
    have br := inp.right.node.bound
    have cl := inp.left.cap
    have cr := inp.right.cap
    have A2 := (out_facts 2 (by decide)).1
    have A3 := (out_facts 3 (by decide)).1
    have W2 := wideL 2 (by decide)
    have W3 := wideL 3 (by decide)
    obtain ⟨-, x29, -, rs, -⟩ := inp.words
    have lft : HT3.Root.left t i = TopBatch.w (ptrP 2 L[i]) := by
      unfold HT3.Root.left TopCombine.lp
      rw [x29, TopCombine.ptr, prep_cread, ← TopCombine.ptr, ptrL]
    have rgt : HT3.Root.right t j = TopBatch.w (ptrP 3 R[j]) := by
      unfold HT3.Root.right TopCombine.rp
      rw [rs, TopCombine.ptr, prep_cread, ← TopCombine.ptr, ptrR]
    have al : HT3.Root.Aligned t i j := by
      unfold HT3.Root.Aligned
      rw [lft, rgt, TopBatch.small (by unfold ptrP; omega), TopBatch.small (by unfold ptrP; omega)]
      unfold ptrP
      omega
    obtain ⟨v, scan, keepV, pairV, modeV, term, saved⟩ := HT3.Root.offer liveBlocks.batch rdy fi al
    refine (SimRun.of_steps_val _ scan).conseq
      ((show 5 + TopCombine.pairCost _ i j ≤ _ from cost ▸ kb).trans (bound _ _ (by omega) (by omega))) ?_
    rintro z o c ⟨rfl, rfl, rfl⟩ -
    refine ⟨?_, saved, rfl, fair_steps scan⟩
    obtain ⟨tpc, tm, f17, f18, tp⟩ := term
    refine ⟨tpc, tm, f17, f18, tp.trans ?_⟩
    have p17 : (HT3.Root.chosen t i j).getReg .x17 = slotAt 2 L[i] := by
      simp only [HT3.Root.chosen, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
      rw [lft]; rfl
    have p18 : (HT3.Root.chosen t i j).getReg .x18 = slotAt 3 R[j] := by
      simp only [HT3.Root.chosen, MachineState.getReg_setReg_eq]
      rw [rgt]; rfl
    simp only
    rw [TopCall.pair,
      node_at (t := t) p17 rfl (inp.left.node.slots _ li),
      node_at (t := t) p18 rfl (inp.right.node.slots _ rj)]
    simp only [scanFull, Function.comp_apply, KeygenTie.narrow, pick_up H 2 _ (by decide),
      pick_up H 3 _ (by decide), atE,
      List.getD_eq_getElem _ _ li, List.getD_eq_getElem _ _ rj]
end

#print axioms sign_root_pick
end Alias29.U2752.Top.Mem
