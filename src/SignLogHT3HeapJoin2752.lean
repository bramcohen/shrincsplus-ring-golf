import SignLogHT3HeapSeparate2752
import Top2752ScanJoinBatch

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr lists capacity)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {E s t : MachineState} {im : Image} {b : Word} {T : Leaves}
  {A H : Heap} {j : Nat}

theorem State.pre (lo : 2 ≤ j) (hj : j < 412) {m : MachineState} (h : State b E T A j m H) :
    JoinPre b T j H m := by
  have j8 : j < 824 := by omega
  obtain ⟨node, cursor, draws⟩ := h.descent.join lo hj
  have fl := h.finished (2 * j) (by omega) (by omega)
  have fr := h.finished (2 * j + 1) (by omega) (by omega)
  have xl := chOf_X H j fl.done_le
  have yl := chOf_Y H j fr.done_le
  obtain ⟨o1, o2, o3⟩ := h.pending j (by omega) le_rfl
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
  have small : SmallLR (H j).es := by
    intro e he
    obtain ⟨l,r⟩ := h.links j lo hj e he
    have ul := wideL (2*j) (by omega)
    have ur := wideL (2*j+1) (by omega)
    have dl := fl.kid.node.bound.trans fl.kid.cap
    have dr := fr.kid.node.bound.trans fr.kid.cap
    constructor <;> omega
  have pc := h.pc
  have mode := h.mode
  rw [if_neg (by omega)] at pc mode
  refine ⟨pc, h.frame, mode, held, cursor, by rw [xl, yl]; exact draws, fl, fr, ?_, ?_, ?_,
    small⟩
  · rw [frame_read m j8 (show 48 < 64 by decide) rfl 0 (by decide) (by omega)]; exact o1
  · rw [frame_read m j8 (show 56 < 64 by decide) rfl 0 (by decide) (by omega)]; exact o3
  · rw [frame_read m j8 (show 48 < 64 by decide) rfl 1 (by decide) (by omega)]; exact o2

theorem State.join (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 2 ≤ j) (hi : j < 412) :
    SimRun im s (batchNode T j H) (joinSteps j)
      (fun t G _ => State b E T A (j-1) t G) := by
  have run := join_batch code lo hi (v.pre lo hi)
  refine (run.inv (batch_indices T lo hi v.links v.descent v.finished)).conseq le_rfl ?_
  rintro u G cost ⟨⟨out,ch⟩,ix⟩ _
  have eq : Same j s u := out.mem
  have hj : j < 824 := by omega
  refine ⟨?_,out.frame,?_,
    v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
      (fun p g => eq p (protected_out g lo hj)),out.env,eq.pending lo hj v.pending,
    v.descent.advance lo ch (fun _ _ lt _ own => eq _ (before_out hj lt own)),
    eq.publish hj v.finished out.fin ch,links_advance v.links ch (fun _ => ix)⟩
  · simp only [out.pc,TopBatch.combinePC,seek_pc,show j - 1 = 1 ↔ j = 2 by omega]
  · simp only [out.mode,show j - 1 = 1 ↔ j = 2 by omega]

def allowance (j : Nat) := if 412 ≤ j then 645 else joinSteps j
def budget (n : Nat) := ∑ j ∈ Finset.Ico 2 (n+2), allowance j

theorem State.down (code : HT3.Matched.Blocks im b) (n : Nat) (hi : n ≤ 822)
    (v : State b E T A (n+1) s H) :
    SimRun im s (batchDown T n H) (budget n) (fun t G _ => State b E T A 1 t G) := by
  induction n generalizing s H with
  | zero =>
    rw [batchDown]
    refine (SimRun.of_steps_val H (Steps.refl (image := im) s)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact v
  | succ n ih =>
    have one : SimRun im s (batchNode T (n+2) H) (allowance (n+2))
        (fun t G _ => State b E T A (n+1) t G) := by
      unfold allowance
      split
      next tip => exact v.tip code tip (by omega)
      next join => exact v.join code (by omega) (by omega)
    have add : budget (n+1) = allowance (n+2) + budget n := by
      unfold budget
      rw [Finset.sum_Ico_succ_top (show 2 ≤ n+2 by omega),Nat.add_comm]
    rw [batchDown,add]
    refine (SimRun.bind one (ideal₂ := batchDown T n)
      (P₂ := fun _ _ _ t G _ => State b E T A 1 t G) (m₂ := budget n)
      (fun _ _ _ st _ => ih (by omega) st)).conseq le_rfl ?_
    rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
    exact done

#print axioms State.pre
#print axioms State.join
#print axioms State.down
end Alias29.U2752.Top.Mem.SignerHeap
