import Top2752ScanRoot
import Top2752ScanFinishedGap
import Top2752ScanUseTurn
import HT3WorkspaceFrame
import Top2752ScanBlocks
import SignLogHT3HeapIndex2752
import Top2752ScanRetryTip
import Top2752ScanFinishedTip

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open RiscvZkvm.Rv64
open Alias29.Images
open HT3.Frames (lists capacity)
open HT3.Launch (CallerAddr CallerFrame)
variable {j : Nat} {p : Word} {s t E : MachineState}

private theorem allocation (lo : 2 ≤ j) (hi : j ≤ 824) :
    (lists j).toNat ≤ 0xc0000 + 72 * ∑ i ∈ Finset.Ico 2 j, bnd i := by
  induction j,lo using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self,Finset.sum_empty]
    decide
  | succ i low ih =>
    have le : capacity i ≤ bnd i := by
      rw [bnd]
      split
      next h => rw [cap_tip h]
      next =>
        rw [capacity,if_neg (by omega)]
        unfold capAt
        omega
    have up : i < 824 := by omega
    have prev := ih (by omega)
    rw [next_list_eq up,out_eq i up,Finset.sum_Ico_succ_top low]
    omega

theorem allocation_end (lo : 2 ≤ j) (hi : j < 824) :
    outAt j + 8 * capacity j ≤ 9216192 := by
  have total := bnd_total
  rw [sum_cut 2 (j+1) 824 (by omega) hi] at total
  have last := allocation (j := j+1) (by omega) hi
  rw [next_list_eq hi] at last
  omega

def Protected (p : Word) := CallerAddr p ∨ p = 0xb2000

private theorem protected_ranges (g : Protected p) :
    (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) ∧
    (p.toNat < 0x80000 ∨ p.toNat = 0xb2000 ∨ 0xff6000 ≤ p.toNat) := by
  rcases g with (low|mid|high)|rfl
  · omega
  · omega
  · omega
  · decide

theorem protected_writes (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) {k : Nat}
    (cap : k ≤ 2 * capacity j) : ¬ Writes j k p := by
  have r := protected_ranges g
  have low := lists_lo' hi
  have endp := allocation_end lo hi
  rw [out_eq j hi] at endp
  rintro (⟨_,_⟩|rfl|⟨_,_⟩)
  · omega
  · have := addr_nat' hi; omega
  · omega

theorem protected_away (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) : Away j p := by
  have r := protected_ranges g
  have low := lists_lo' hi
  have endp := allocation_end lo hi
  have off := out_eq j hi
  exact ⟨protected_writes g lo hi le_rfl,by omega,by omega⟩

theorem protected_touch {S : Shape} (g : Protected p) (wf : Wf S) : ¬ Touch S p := by
  have r := protected_ranges g
  rintro (⟨_,_⟩|⟨i,mem,area⟩)
  · omega
  obtain ⟨lo,hi⟩ := wf_nodes S wf i mem
  rcases area with eq|rfl|range
  · exact protected_writes g lo hi (Nat.zero_le _) (.inr (.inl eq))
  · have := frame_nat (i := i) hi (show 24 < 64 by decide)
    omega
  · exact protected_writes g lo hi (k := capacity i) (by omega) (.inr (.inr range))

structure Kept (E s : MachineState) : Prop where
  saved : TopCall.Saved s 0x1010
  stack : s.getReg .x2 = 0x18d0
  caller : CallerFrame E s

theorem Kept.move (v : Kept E s) (x2 : t.getReg .x2 = s.getReg .x2)
    (x3 : t.getReg .x3 = s.getReg .x3)
    (mem : ∀ p, Protected p → t.getMem p = s.getMem p) : Kept E t :=
  ⟨⟨x3.trans v.saved.ctrl,(mem _ (.inr rfl)).trans v.saved.link⟩,
    x2.trans v.stack,fun p hp => (mem p (.inl hp)).trans (v.caller p hp)⟩

theorem Kept.fill (v : Kept E s) (regs : RegsPreserved visitRegs s t)
    (mem : ∀ p, ¬ Touch rootShapes.1 p → ¬ Touch rootShapes.2 p → p ≠ frameAt 1 24 →
      t.getMem p = s.getMem p) : Kept E t := by
  refine v.move (regs _ (by decide)) (regs _ (by decide)) fun p g =>
    mem p (protected_touch g root_kids.wl) (protected_touch g root_kids.wr) ?_
  rintro rfl
  have := protected_ranges g
  have pos := frame_nat (i := 1) (by decide) (show 24 < 64 by decide)
  omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3.Frames (addr)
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
end
#print axioms retry_start
#print axioms State.tip
end Alias29.U2752.Top.Mem.SignerHeap
