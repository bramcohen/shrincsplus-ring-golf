import SignLogHT3HeapJoin2752
import SignLogCapMeterDown2752

/-! Reprice the frame update of SignLogHT3HeapStart2752 and
SignLogHT3HeapJoin2752. See docs/reduction/LogCapMeter2752.md. -/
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

theorem State.tip_metered (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 412 ≤ j) (hi : j < 824) :
    SimRun im s (batchNode T j H) 645 (fun t G c => State b E T A (j-1) t G ∧ Meter.Charge (Meter.quota j) 1935 c) := by
  have pc := v.pc
  have mode := v.mode
  rw [if_neg (by omega)] at pc mode
  have run := tip_batch_counted code T lo hi H pc v.frame mode v.env (v.descent.tip lo)
  refine (run.inv (batchNode_completed T j H)).conseq le_rfl ?_
  rintro u G cost ⟨⟨done,fair,bl,complete,out⟩,changed⟩ le
  constructor
  case right =>
    unfold Meter.Charge Meter.quota
    rw [if_pos lo]
    have := fair.1
    omega
  have finished := done.finished lo hi complete out v.finished
  have pending := (done.preserved lo hi v.kept.saved v.pending).2.2
  have descent := done.descending lo hi v.descent changed
  obtain ⟨_,_,_,next,frame,flag,env,_,_,_,regs,mem⟩ := done
  refine ⟨next.trans (if_neg (by omega)).symm,frame,flag.trans (if_neg (by omega)).symm,
    v.kept.move (regs _ (by decide)) (regs _ (by decide)) ?_,env,pending,descent,finished,
    links_advance v.links changed (fun h => False.elim (by omega))⟩
  intro p g
  obtain ⟨writes,head,arr⟩ := protected_away g (by omega) hi
  rw [cap_tip lo] at writes arr
  apply mem _ _ (by omega) (by omega)
  rintro (buf|cursor|⟨low,up⟩)
  · exact writes (.inl buf)
  · exact writes (.inr (.inl cursor))
  · exact writes (.inr (.inr ⟨low,by omega⟩))

theorem State.join_metered (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 2 ≤ j) (hi : j < 412) :
    SimRun im s (batchNode T j H) (Meter.joinSteps2 j)
      (fun t G c => State b E T A (j-1) t G ∧ Meter.Charge (Meter.quota j) 1935 c) := by
  have run := Meter.join_batch2 code lo hi (v.pre lo hi)
  refine (run.inv (batch_indices T lo hi v.links v.descent v.finished)).conseq le_rfl ?_
  rintro u G cost ⟨⟨⟨out,bl⟩,ch⟩,ix⟩ _
  constructor
  case right =>
    unfold Meter.Charge Meter.quota
    rw [if_neg (by omega)]
    exact ⟨bl,le_trans (le_of_eq out.fair.1) (Nat.le_add_right _ _)⟩
  have eq : Same j s u := out.mem
  have hj : j < 824 := by omega
  refine ⟨?_,out.frame,?_,
    v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
      (fun p g => eq p (protected_out g lo hj)),out.env,eq.pending lo hj v.pending,
    v.descent.advance lo ch (fun _ _ lt _ own => eq _ (before_out hj lt own)),
    eq.publish hj v.finished out.fin ch,links_advance v.links ch (fun _ => ix)⟩
  · simp only [out.pc,TopBatch.combinePC,seek_pc,show j - 1 = 1 ↔ j = 2 by omega]
  · simp only [out.mode,show j - 1 = 1 ↔ j = 2 by omega]


theorem State.down_metered (code : HT3.Matched.Blocks im b) (n : ℕ) (hi : n ≤ 822)
    (v : State b E T A (n+1) s H) :
    SimRun im s (batchDown T n H) (Meter.budget n)
      (fun t G c => State b E T A 1 t G ∧ Meter.Charge (Meter.callsAt n) (1935*n) c) := by
  refine Meter.descend (R := State b E T A) ?_ n hi v
  intro j t G lo hj st
  unfold Meter.allowance
  split
  next h => exact st.tip_metered code h hj
  next h => exact st.join_metered code lo (by omega)

#print axioms State.tip_metered
#print axioms State.join_metered
#print axioms State.down_metered
end Alias29.U2752.Top.Mem.SignerHeap
