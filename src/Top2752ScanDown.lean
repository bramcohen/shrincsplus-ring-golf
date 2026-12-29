import Top2752ScanJoinTight
import Top2752ScanFinishedTip
import Top2752ScanRetryTip
import Top2752ScanIndices

/-!
# The frames of the retry pass in order: `batchDown`

Status: proves that the machine simulates `batchDown T n H` from `seek` at frame `n + 1` down to
the root pair, for `1 ≤ n ≤ 822`, and starts it from the retry state after the first pass; not
shown: the root pick after the last join.

Definitions.
* `DownAt b T A H j m`: at `m`, seek of the batch code with x4 = frame `j` and x7 = 1,
  `Env m T j`, `Descending m A H j` (frames `2..j` still hold the snapshot `A`), frames above `j`
  are `FinishedFrames`, frames `1..j` keep OUT, USED and STOP (`PendingOutputs`), the return
  link is saved, and every list of `A` has small child indices.
* `RootAt b T A H t`: the state after the last join: the root pair label with x4 = frame 1 and
  x7 = 2, `Env t T 1`, `Descending t A H 1`, `FinishedFrames t H 1`, OUT, USED and STOP of
  frame 1 and the saved link.
* `stepAt j`: 645 at a tip, `joinSteps2 j` at a join; `downSteps n` sums it over frames
  `2..n + 1`. `blockAt j`: 5 at a tip, `2 cap j` at a join; `downBlocks n` sums it the same way.

Statements.
* `down_tip`, `down_join`: one frame, from `DownAt` at `j` to `DownAt` at `j - 1`, or to
  `RootAt` after frame 2.
* `down_run`: `batchDown T n H` from `DownAt` at `n + 1` to `RootAt`, within `downSteps n`,
  with at most `downBlocks n` blocks.
* `RetryAt.down`: from `RetryAt T x s` and the first-pass indices, `batchDown T 822` on
  `retryHeap x` ends in `RootAt`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {im : Image} {b : Word}

private theorem bind_flat {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun im s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun im t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun im s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

structure DownAt (b : Word) (T : Leaves) (A H : Heap) (j : Nat) (m : MachineState) : Prop where
  pc : m.pc = TopCombine.loc b 141
  frame : m.getReg .x4 = addr j
  mode : m.getReg .x7 = 1
  env : Env m T j
  desc : Descending m A H j
  fin : FinishedFrames m H j
  pend : PendingOutputs m j
  saved : TopCall.Saved m 0x1020
  small : ∀ i, SmallLR (A i).es

structure RootAt (b : Word) (T : Leaves) (A H : Heap) (t : MachineState) : Prop where
  pc : t.pc = TopBatch.combine (TopCombine.loc b 300)
  frame : t.getReg .x4 = addr 1
  mode : t.getReg .x7 = 2
  env : Env t T 1
  desc : Descending t A H 1
  fin : FinishedFrames t H 1
  pend : PendingOutputs t 1
  saved : TopCall.Saved t 0x1020

def stepAt (j : Nat) : Nat := if 412 ≤ j then 645 else joinSteps2 j

def downSteps (n : Nat) : Nat := ∑ j ∈ Finset.Ico 2 (n + 2), stepAt j

def blockAt (j : Nat) : Nat := if 412 ≤ j then 5 else 2 * capacity j

def downBlocks (n : Nat) : Nat := ∑ j ∈ Finset.Ico 2 (n + 2), blockAt j

theorem downSteps_one : downSteps 1 = joinSteps2 2 := by
  simp [downSteps, stepAt]

theorem downSteps_succ (n : Nat) : downSteps (n + 1) = stepAt (n + 2) + downSteps n := by
  unfold downSteps
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
  exact Nat.add_comm _ _

theorem downBlocks_one : downBlocks 1 = 2 * capacity 2 := by
  simp [downBlocks, blockAt]

theorem downBlocks_succ (n : Nat) : downBlocks (n + 1) = blockAt (n + 2) + downBlocks n := by
  unfold downBlocks
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
  exact Nat.add_comm _ _

variable {T : Leaves} {A H : Heap} {j : Nat}

/-! ### What a join keeps -/

private theorem wideG : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 64 * capacity i ≤ 2^24 := by
  decide +kernel

private theorem outG : ∀ i, i < 412 → (lists i).toNat + 64 * capacity i ≤ outAt i := by
  intro i hi
  exact (lay_facts hi).2.2.1

theorem kept_frame (lo : 2 ≤ j) (hj : j < 412) {i off : Nat} (hi : i < 824) (ne : i ≠ j)
    (ho : off + 8 ≤ 64) : JoinKept j (frameAt i off) := by
  have j8 : j < 824 := by omega
  have f := frame_nat hi (show off < 64 by omega)
  obtain ⟨L1, L2, L3, -⟩ := lay_facts hj
  refine ⟨⟨fun w => ?_, ?_, .inl (by omega)⟩, frame_ne hi j8 (by omega) (by decide) (.inl ne)⟩
  · rcases w with ⟨a1, a2⟩ | e | ⟨a1, a2⟩
    · omega
    · have := congrArg BitVec.toNat e
      rw [f, addr_nat' j8] at this
      omega
    · omega
  · rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · left; omega
    · right; omega

theorem kept_high (lo : 2 ≤ j) (hj : j < 412) {p : Word}
    (hp : outAt j + 4 * capacity j ≤ p.toNat) : JoinKept j p := by
  have j8 : j < 824 := by omega
  obtain ⟨L1, L2, L3, -⟩ := lay_facts hj
  refine ⟨⟨fun w => ?_, .inr (by omega), .inr hp⟩, fun e => ?_⟩
  · rcases w with ⟨a1, a2⟩ | e | ⟨a1, a2⟩
    · omega
    · have := congrArg BitVec.toNat e
      rw [addr_nat' j8] at this
      omega
    · omega
  · have := congrArg BitVec.toNat e
    rw [frame_nat j8 (by decide)] at this
    omega

theorem kept_own (lo : 2 ≤ j) (hj : j < 412) {k : Nat} (_hk : 2 ≤ k) (kj : k < j) {p : Word}
    (hp : Own k (capacity k) p) : JoinKept j p := by
  have j8 : j < 824 := by omega
  have k8 : k < 824 := by omega
  rcases hp with rfl | rfl | ⟨i, hn, a, ha, rfl⟩
  · exact kept_frame lo hj k8 (by omega) (by decide)
  · exact kept_frame lo hj k8 (by omega) (by decide)
  obtain ⟨L1, L2, L3, -⟩ := lay_facts hj
  have mono := wide_mono kj j8
  have wk := wideG k k8
  have sn := slot_nat (j := k) (i := i) (d := 8 * a) (by omega) (by omega)
  refine ⟨⟨fun w => ?_, .inr (by rw [sn]; omega), .inl (by rw [sn]; omega)⟩, fun e => ?_⟩
  · rcases w with ⟨a1, a2⟩ | e | ⟨a1, a2⟩
    · rw [sn] at a1; omega
    · have := congrArg BitVec.toNat e
      rw [sn, addr_nat' j8] at this
      omega
    · rw [sn] at a1; omega
  · have := congrArg BitVec.toNat e
    rw [sn, frame_nat j8 (by decide)] at this
    omega

theorem kept_link (lo : 2 ≤ j) (hj : j < 412) : JoinKept j 0xb2000 := by
  have j8 : j < 824 := by omega
  have ctrl : (0xb2000 : Word).toNat = 0xb2000 := rfl
  obtain ⟨L1, L2, L3, -⟩ := lay_facts hj
  refine ⟨⟨fun w => ?_, .inr (by rw [ctrl]; omega), .inl (by rw [ctrl]; omega)⟩, fun e => ?_⟩
  · rcases w with ⟨a1, a2⟩ | e | ⟨a1, a2⟩
    · omega
    · have := congrArg BitVec.toNat e
      rw [addr_nat' j8] at this
      omega
    · omega
  · have := congrArg BitVec.toNat e
    rw [frame_nat j8 (by decide)] at this
    omega

/-! ### One frame -/

theorem down_tip (c : HT3.Matched.Blocks im b) (hj : 412 ≤ j) (hi : j < 824) {m : MachineState}
    (h : DownAt b T A H j m) :
    SimRun im m (batchNode T j H) 645 (fun t H' cost => DownAt b T A H' (j - 1) t ∧ Fair cost ∧
      cost.blocks ≤ 5) := by
  refine ((tip_batch_counted c T hj hi H h.pc h.frame h.mode h.env (h.desc.tip hj)).inv
    (batchNode_completed T j H)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨done, fair, blk, comp, out⟩, ch⟩ -
  have desc := done.descending hj hi h.desc ch
  have fin := done.finished hj hi comp out h.fin
  obtain ⟨saved, -, pend⟩ := done.preserved hj hi h.saved h.pend
  obtain ⟨_, -, -, pc, x4, x7, env, -⟩ := done
  exact ⟨⟨pc, x4, x7, env, desc, fin, pend, saved, h.small⟩, fair, by omega⟩

/-- The input of `join_batch` from `DownAt`. -/
theorem DownAt.pre (lo : 2 ≤ j) (hj : j < 412) {m : MachineState} (h : DownAt b T A H j m) :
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

/-- What every later frame needs after a join. -/
theorem JoinBatchOut.next (lo : 2 ≤ j) (hj : j < 412) {m t : MachineState} {H' : Heap}
    {cost : ExecCost} (h : DownAt b T A H j m) (jo : JoinBatchOut b T j m t H' cost)
    (ch : Completed H j H') :
    Descending t A H' (j - 1) ∧ FinishedFrames t H' (j - 1) ∧ PendingOutputs t (j - 1) ∧
      TopCall.Saved t 0x1020 := by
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

theorem down_join (c : HT3.Matched.Blocks im b) (lo : 3 ≤ j) (hj : j < 412) {m : MachineState}
    (h : DownAt b T A H j m) :
    SimRun im m (batchNode T j H) (joinSteps2 j)
      (fun t H' cost => DownAt b T A H' (j - 1) t ∧ Fair cost ∧
        cost.blocks ≤ 2 * capacity j) := by
  refine (join_batch2 c (by omega) hj (h.pre (by omega) hj)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨jo, blk⟩, ch⟩ -
  obtain ⟨desc, fin, pend, saved⟩ := jo.next (by omega) hj h ch
  have n2 : j ≠ 2 := by omega
  refine ⟨⟨?_, jo.frame, ?_, jo.env, desc, fin, pend, saved, h.small⟩, jo.fair, blk⟩
  · rw [jo.pc, if_neg n2, seek_pc]
  · rw [jo.mode, if_neg n2]

theorem down_root (c : HT3.Matched.Blocks im b) {m : MachineState} (h : DownAt b T A H 2 m) :
    SimRun im m (batchNode T 2 H) (joinSteps2 2)
      (fun t H' cost => RootAt b T A H' t ∧ Fair cost ∧ cost.blocks ≤ 2 * capacity 2) := by
  refine (join_batch2 c le_rfl (by decide) (h.pre le_rfl (by decide))).conseq le_rfl ?_
  rintro t H' cost ⟨⟨jo, blk⟩, ch⟩ -
  obtain ⟨desc, fin, pend, saved⟩ := jo.next le_rfl (by decide) h ch
  refine ⟨⟨?_, jo.frame, ?_, jo.env, desc, fin, pend, saved⟩, jo.fair, blk⟩
  · rw [jo.pc, if_pos rfl]
  · rw [jo.mode, if_pos rfl]

/-! ### All frames -/

theorem down_run (c : HT3.Matched.Blocks im b) :
    ∀ n, 1 ≤ n → n + 1 < 824 → ∀ (m : MachineState) (H : Heap), DownAt b T A H (n + 1) m →
      SimRun im m (batchDown T n H) (downSteps n)
        (fun t H' cost => RootAt b T A H' t ∧ Fair cost ∧ cost.blocks ≤ downBlocks n)
  | 0, h0, _, _, _, _ => absurd h0 (by decide)
  | 1, _, _, m, H, h => by
    rw [downSteps_one, show joinSteps2 2 = joinSteps2 2 + 0 from rfl]
    refine bind_flat (down_root c h) fun t H' c₁ hp _ => ?_
    refine (SimRun.of_steps_val H' (Steps.refl t)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ -
    refine ⟨hp.1, by simpa only [ExecCost.add, Nat.add_zero] using hp.2.1, ?_⟩
    rw [downBlocks_one]
    simpa only [ExecCost.add, Nat.add_zero] using hp.2.2
  | n + 2, _, hn, m, H, h => by
    have ih := down_run c (n + 1) (by omega) (by omega)
    rw [downSteps_succ, downBlocks_succ]
    show SimRun im m (batchNode T (n + 3) H >>= batchDown T (n + 1)) _ _
    have step : SimRun im m (batchNode T (n + 3) H) (stepAt (n + 3))
        (fun t H' cost => DownAt b T A H' (n + 2) t ∧ Fair cost ∧
          cost.blocks ≤ blockAt (n + 1 + 2)) := by
      unfold stepAt blockAt
      split
      · exact down_tip c (by omega) (by omega) h
      · exact down_join c (by omega) (by omega) h
    refine bind_flat step fun t H' c₁ hp _ => (ih t H' hp.1).conseq le_rfl ?_
    rintro u H'' c₂ ⟨root, fair, blk⟩ -
    refine ⟨root, Fair.add hp.2.1 fair, ?_⟩
    have := hp.2.2
    simp only [ExecCost.add]
    omega

/-! ### From the retry state -/

theorem RetryAt.downAt {x : Half} {s : MachineState} (h : RetryAt T x s)
    (idx : FirstIndices (.retry x)) :
    DownAt 0x1148 T (retryHeap x) (retryHeap x) 823 s :=
  ⟨h.pc, h.frame, h.mode, h.env, h.pass.descending, FinishedFrames.empty s _, h.pending,
    h.saved, retry_smallLR idx⟩

theorem RetryAt.down {x : Half} {s : MachineState} (h : RetryAt T x s)
    (idx : FirstIndices (.retry x)) :
    SimRun Keygen.Image2752.image s (batchDown T 822 (retryHeap x)) (downSteps 822)
      (fun t H' cost => RootAt 0x1148 T (retryHeap x) H' t ∧ Fair cost ∧
        cost.blocks ≤ downBlocks 822) :=
  down_run HT3.Matched.keygen 822 (by decide) (by decide) s _ (h.downAt idx)

#print axioms kept_frame
#print axioms kept_high
#print axioms kept_own
#print axioms kept_link
#print axioms down_tip
#print axioms DownAt.pre
#print axioms JoinBatchOut.next
#print axioms down_join
#print axioms down_root
#print axioms down_run
#print axioms RetryAt.down

end Alias29.U2752.Top.Mem
