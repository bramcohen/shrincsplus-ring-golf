import Top2752ScanDescend
import Top2752ScanRetryTip
import Top2752ScanFinishedTip

/-!
# Recovery from frame 823 down to the first join

`tipWalk T n H` performs the tip prefix of `batchDown T (n + 410) H`, leaving
`batchDown T 410` at the first join. The splitting lemma identifies this program
inside `recover` before any oracle answers are chosen.

`RetryAt.tips` simulates all 412 tips. It keeps the link, mode, HASH environment,
pending frame headers, snapshot, cursors and physical layout of finished frames.
Each draw costs one block. The total is exactly the number of missing entries
in the initial tip lists, at most 2,060 blocks. The step allowance is 265,740.

The simulation stops at frame 411. It does not execute the joins or root.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr)
set_option autoImplicit false

def tipWalk (T : Leaves) : Nat → Heap → OracleComp HashSpec Heap
  | 0, H => pure H
  | n + 1, H => do
    let H' ← batchNode T (n + 412) H
    tipWalk T n H'

theorem batchDown_tips (T : Leaves) (n : Nat) (H : Heap) :
    batchDown T (n + 410) H = (tipWalk T n H >>= batchDown T 410) := by
  induction n generalizing H with
  | zero => rw [tipWalk, pure_bind]
  | succ n ih =>
    rw [show n.succ + 410 = (n + 410) + 1 by omega, batchDown, tipWalk, bind_assoc]
    exact bind_congr fun H' => ih H'

theorem recover_tips (T : Leaves) (x : Half) :
    recover T x = (do
      let H ← tipWalk T 412 (retryHeap x)
      let F ← batchDown T 410 H
      pure (rootPick F)) := by
  unfold recover retryHeap
  rw [show 822 = 412 + 410 by decide, batchDown_tips, bind_assoc]

/-- Number of nonces still to be tried in the tip frames below the boundary. -/
def tipBlocks (A : Heap) (n : Nat) : Nat :=
  ∑ i ∈ Finset.Ico 412 (n + 412), (5 - (A i).es.length)

theorem tipBlocks_succ (A : Heap) (n : Nat) :
    tipBlocks A (n + 1) = (5 - (A (n + 412)).es.length) + tipBlocks A n := by
  unfold tipBlocks
  rw [show n + 1 + 412 = (n + 412) + 1 by omega,
    Finset.sum_Ico_succ_top (by omega : 412 ≤ n + 412), Nat.add_comm]

theorem tipBlocks_le (A : Heap) (n : Nat) : tipBlocks A n ≤ 5 * n := by
  induction n with
  | zero => simp [tipBlocks]
  | succ n ih => rw [tipBlocks_succ]; omega

/-- The nonroot boundary at seek. Completed frames occupy the suffix above `j`. -/
structure RecoverAt (T : Leaves) (A : Heap) (m : MachineState) (H : Heap) (j : Nat) : Prop where
  pc : m.pc = TopCombine.loc 0x1148 141
  frame : m.getReg .x4 = addr j
  mode : m.getReg .x7 = 1
  saved : TopCall.Saved m 0x1020
  env : Env m T j
  pending : PendingOutputs m j
  descending : Descending m A H j
  finished : FinishedFrames m H j

variable {T : Leaves} {A H : Heap} {m : MachineState} {j : Nat} {x : Half}

theorem RetryAt.start (h : RetryAt T x m) :
    RecoverAt T (retryHeap x) m (retryHeap x) 823 :=
  ⟨h.pc, h.frame, h.mode, h.saved, h.env, h.pending,
    h.pass.descending, FinishedFrames.empty _ _⟩

theorem RecoverAt.tip (h : RecoverAt T A m H j) (lo : 412 ≤ j) (hi : j < 824) :
    SimRun Keygen.Image2752.image m (batchNode T j H) 645 (fun t H' cost =>
      RecoverAt T A t H' (j - 1) ∧ t.getReg .x28 = m.getReg .x28 ∧
      Fair cost ∧ cost.blocks = 5 - (A j).es.length) := by
  have run := tip_batch_counted HT3.Matched.keygen T lo hi H h.pc h.frame h.mode h.env
    (h.descending.tip lo)
  refine (run.inv (batchNode_completed T j H)).conseq le_rfl ?_
  rintro t H' cost ⟨⟨done, fair, blocks, comp, out⟩, growth⟩ -
  obtain ⟨saved, last, pending⟩ := done.preserved lo hi h.saved h.pending
  have next := done.descending lo hi h.descending growth
  have finished := done.finished lo hi comp out h.finished
  obtain ⟨_, -, -, pc, frame, mode, env, -⟩ := done
  rw [(h.descending.pending j (by omega) le_rfl).1] at blocks
  exact ⟨⟨pc, frame, mode, saved, env, pending, next, finished⟩, last, fair, blocks⟩

theorem RecoverAt.walk : ∀ (n : Nat) (s : MachineState) (H : Heap), n ≤ 412 →
    RecoverAt T A s H (n + 411) →
    SimRun Keygen.Image2752.image s (tipWalk T n H) (645 * n)
      (fun t H' cost => RecoverAt T A t H' 411 ∧ t.getReg .x28 = s.getReg .x28 ∧
        Fair cost ∧ cost.blocks = tipBlocks A n)
  | 0, s, H, _, h => by
    rw [tipWalk]
    refine (SimRun.of_steps_val _ (Steps.refl s)).conseq le_rfl ?_
    rintro t H' cost ⟨rfl, rfl, rfl⟩ -
    exact ⟨h, rfl, fair_zero, by simp [tipBlocks]⟩
  | n + 1, s, H, hn, h => by
    rw [tipWalk]
    have run := h.tip (by omega) (by omega)
    refine (SimRun.bind run (m₂ := 645 * n)
      (P₂ := fun u _ _ t H' cost => RecoverAt T A t H' 411 ∧ t.getReg .x28 = u.getReg .x28 ∧
        Fair cost ∧ cost.blocks = tipBlocks A n) ?_).conseq (by omega) ?_
    · rintro t H' cost ⟨next, -⟩ -
      exact RecoverAt.walk n t H' (by omega) next
    · rintro t H' cost ⟨_, _, c₁, c₂, ⟨-, reg₁, f₁, b₁⟩, -,
        ⟨last, reg₂, f₂, b₂⟩, -, rfl⟩ -
      refine ⟨last, reg₂.trans reg₁, Fair.add f₁ f₂, ?_⟩
      rw [tipBlocks_succ]
      exact congrArg₂ Nat.add b₁ b₂

theorem RetryAt.tips (h : RetryAt T x m) :
    SimRun Keygen.Image2752.image m (tipWalk T 412 (retryHeap x)) 265740
      (fun t H cost => RecoverAt T (retryHeap x) t H 411 ∧ t.getReg .x28 = addr 823 ∧
        Fair cost ∧ cost.blocks = tipBlocks (retryHeap x) 412 ∧ cost.blocks ≤ 2060 ∧
        cost.cycles ≤ 130 * cost.blocks + 4 * 265740) := by
  refine (RecoverAt.walk 412 m _ le_rfl h.start).conseq le_rfl ?_
  rintro t H cost ⟨next, reg, fair, blocks⟩ steps
  refine ⟨next, reg.trans h.last, fair, blocks, by rw [blocks]; exact tipBlocks_le _ 412, ?_⟩
  have := fair.1
  omega

#print axioms recover_tips
#print axioms RecoverAt.tip
#print axioms RecoverAt.walk
#print axioms RetryAt.tips

end Alias29.U2752.Top.Mem
