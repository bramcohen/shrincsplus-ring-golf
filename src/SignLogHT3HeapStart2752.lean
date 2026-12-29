import SignLogHT3HeapBounds2752
import SignLogHT3HeapIndex2752
import Top2752ScanRetryTip
import Top2752ScanFinishedTip

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr lists capacity)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

structure State (b : Word) (E : MachineState) (T : Leaves) (A : Heap)
    (j : Nat) (s : MachineState) (H : Heap) : Prop where
  pc : s.pc = if j = 1 then TopCombine.loc b 318 else TopCombine.loc b 141
  frame : s.getReg .x4 = addr j
  mode : s.getReg .x7 = if j = 1 then 2 else 1
  kept : Kept E s
  env : Env s T j
  pending : PendingOutputs s j
  descent : Descending s A H j
  finished : FinishedFrames s H j
  links : Links H

variable {E s t : MachineState} {im : Image} {b : Word} {T : Leaves}
  {A H H' : Heap} {j : Nat} {x : Half}

theorem retry_start (v : Kept E s) (last : s.getReg .x28 = addr 823)
    (outs : PendingOutputs s 823) (ro : RootOut b T s t (.retry x))
    (ix : HalfIndexed 1 rootShapes.1 rootShapes.2 x) :
    State b E T (retryHeap x) 823 t (retryHeap x) := by
  obtain ⟨pc,mode,u,ctx,regs,mem,left,right,_,frame,keep,same⟩ := ro
  have ready (i : Nat) (lo : 1 ≤ i) (hi : i < 824) : OutputStart u i := by
    have held (off : Nat) (ho : off = 48 ∨ off = 56) :=
      mem (frameAt i off) (output_untouched root_kids.wl hi ho)
        (output_untouched root_kids.wr hi ho) (by
          intro eq
          have e := congrArg BitVec.toNat eq
          rw [frame_nat hi (by omega),frame_nat (by decide) (by decide)] at e
          omega)
    exact (outs i lo (by omega)).copy (held 48 (.inl rfl)) (held 56 (.inr rfl))
  have before := ctx.env fun i lo hi => (ready i lo hi).1
  exact ⟨pc.trans (seek_pc _),frame.trans ((regs .x28 (by decide)).trans last),mode,
    (v.fill regs mem).move (keep _ (by decide)) (keep _ (by decide)) (fun p _ => same p),
    before.keep le_rfl (RegsPreserved.ports keep (by decide))
      (fun p _ _ => same p) (fun _ _ _ _ _ _ => same _) ((same _).trans ctx.tree),
    fun i lo hi => (ready i lo (by omega)).copy (same _) (same _),
    descending_start (Rep.congr _ _ (fun p _ => same p) left)
      (Rep.congr _ _ (fun p _ => same p) right),
    FinishedFrames.empty _ _,links_start ix⟩

theorem State.tip (v : State b E T A j s H) (code : HT3.Matched.Blocks im b)
    (lo : 412 ≤ j) (hi : j < 824) :
    SimRun im s (batchNode T j H) 645 (fun t G _ => State b E T A (j-1) t G) := by
  have pc := v.pc
  have mode := v.mode
  rw [if_neg (by omega)] at pc mode
  have run := tip_batch_counted code T lo hi H pc v.frame mode v.env (v.descent.tip lo)
  refine (run.inv (batchNode_completed T j H)).conseq le_rfl ?_
  rintro u G cost ⟨⟨done,_,_,complete,out⟩,changed⟩ _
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

#print axioms retry_start
#print axioms State.tip
end Alias29.U2752.Top.Mem.SignerHeap
