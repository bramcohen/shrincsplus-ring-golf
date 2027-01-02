import SignLogHT3HeapStart2752
import Top2752ScanJoinBatch

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Alias29.U2752.Top.Mem.SignerHeap
section
open RiscvZkvm.Rv64
open HT3.Frames (capacity)
variable {j i off : Nat} {p : Word} {s t : MachineState} {H G : Heap}

def Outside (j : Nat) (p : Word) := Away j p ∧ p ≠ frameAt j 24

def Same (j : Nat) (s t : MachineState) :=
  ∀ p, Outside j p → t.getMem p = s.getMem p

theorem protected_out (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) : Outside j p := by
  refine ⟨protected_away g lo hi,?_⟩
  rintro rfl
  rcases g with (l|m|h)|(e|bank)
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := congrArg BitVec.toNat e
    rw [frame_nat hi (by decide)] at this
    change 0x92000 + 64*j + 24 = 0xb2000 at this
    omega
  · have := frame_nat hi (show 24 < 64 by decide); omega

theorem frame_out (hj : j < 824) (hi : i < 824) (ne : i ≠ j) (ofst : off+8 ≤ 64) :
    Outside j (frameAt i off) := by
  have f := frame_nat hi (show off < 64 by omega)
  have low := lists_lo' hj
  have out := out_eq j hj
  refine ⟨⟨frame_not_writes hi hj (by omega) (.inl ne),by omega,by omega⟩,?_⟩
  intro e
  have := congrArg BitVec.toNat e
  rw [f,frame_nat hj (by decide)] at this
  omega

theorem after_out (hj : j < 824) (ge : outAt j + 4 * capacity j ≤ p.toNat) :
    Outside j p := by
  have low := lists_lo' hj
  have out := out_eq j hj
  refine ⟨⟨far_not_writes hj (by omega),.inr (by omega),.inr ge⟩,?_⟩
  rintro rfl
  have := frame_nat hj (show 24 < 64 by decide)
  omega

theorem before_out (hj : j < 824) (lt : i < j) (own : Own i (capacity i) p) :
    Outside j p := by
  have hi : i < 824 := by omega
  have lo := lists_lo' hi
  have base := lists_lo' hj
  have sep := out_before_lists lt hj
  have x := out_eq i hi
  have y := out_eq j hj
  have f := own_far hi (by omega : capacity i ≤ 2 * capacity i) own
  refine ⟨⟨not_writes_nat hj (by omega) (by omega) (.inl (by omega)),by omega,by omega⟩,?_⟩
  rintro rfl
  have := frame_nat hj (show 24 < 64 by decide)
  omega

theorem Same.pending (eq : Same j s t) (lo : 2 ≤ j) (hi : j < 824)
    (pending : PendingOutputs s j) : PendingOutputs t (j-1) := by
  intro i l h
  exact (pending i l (by omega)).copy
    (eq _ (frame_out hi (by omega) (by omega) (by decide)))
    (eq _ (frame_out hi (by omega) (by omega) (by decide)))

theorem Same.finished (eq : Same j s t) (hi : j < 824)
    (fin : FinishedFrames s H j) : FinishedFrames t H j := by
  intro i lt bound
  apply (fin i lt bound).keep bound
  · exact fun off h => eq _ (frame_out hi bound (by omega) h)
  · intro p hp
    have := out_before_lists lt bound
    exact eq p (after_out hi (by omega))

theorem Same.publish (eq : Same j s t) (hi : j < 824)
    (fin : FinishedFrames s H j) (done : FinishedFrame t j (G j)) (ch : Completed H j G) :
    FinishedFrames t G (j-1) :=
  fin.advance done (fun i lt _ => ch.other i (by omega))
    (fun _ lt bound _ h => eq _ (frame_out hi bound (by omega) h))
    (fun _ hp => eq _ (after_out hi hp))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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
end
#print axioms State.pre
#print axioms State.join
#print axioms State.down
end Alias29.U2752.Top.Mem.SignerHeap
