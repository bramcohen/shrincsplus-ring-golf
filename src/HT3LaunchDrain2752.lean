import HT3LaunchGroupCompare2752

/-! Re-enter a lazy STEP-one draw after inserting its only pair.
The saved cursor already equals the exclusive row limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u v : MachineState}
  {j : Nat} {w : List Word}

structure DrawRow (u : MachineState) (j : Nat) : Prop where
  lo : 2 ≤ j
  hi : j < 412
  nonroot : addr j ≠ u.getReg .x6
  room : (word u (addr j) 4).ult (word u (addr j) 8) = true
  left : word u (addr j) 16 = addr (2*j)

theorem seek_code (m : Mode) : CodeAt m.image (seek m) TopSeek.code := by
  cases m with
  | keygen => exact TopSeek.keygen
  | sign => exact TopSeek.signer

private theorem children : ∀ i : Fin 412, let j := i.val
    addr (2*j) ≠ 0 ∧ addr (2*j) + 64 = addr (2*j+1) := by
  decide +kernel

/-- An ordinary left descent is still available on later even STEPs. -/
theorem DrawRow.down {i : Word} (row : DrawRow u j) (a : Seeking m s u w j)
    (step : word u (addr j) 24 = i) (even : offset i = 0#64) (cur : word u (addr j) 28 = 0) :
    ∃ v, Steps m.image u 18 18 v ∧ Seeking m s v w (2*j) ∧ Kept u v := by
  have node := (frame_bounds (le_trans (by decide) row.lo) (row.hi.trans (by decide))).1
  obtain ⟨v,run,pc,frame,keep⟩ := descend_child (seek_code m) a.pc a.frame row.nonroot a.mode
    ⟨node.align,node.hi⟩ row.room row.left (children ⟨j,row.hi⟩).1 step cur
  rw [even,BitVec.add_zero] at frame
  exact ⟨v,run,⟨pc,frame,(keep.regs _ (by decide)).trans a.mode,a.link,a.live.descend keep⟩,keep⟩

structure Drained (m : Mode) (s u v : MachineState) (w : List Word) (j : Nat) : Prop
    extends Seeking m s v ((addr j+24) :: w) j where
  step : word v (addr j) 24 = 2
  cursor : word v (addr j) 28 = 0
  keep : ∀ q, q ≠ addr j+24 → v.getMem q = u.getMem q
  regs : RegsPreserved scratch u v

/-- No partner loads or label conditions are needed. The drawn
label is reloaded, so the right START still needs a valid span. -/
theorem DrawRow.drain (row : DrawRow u j) (a : Seeking m s u w j)
    (step : word u (addr j) 24 = 1)
    (cur : word u (addr j) 28 = word u (addr (2*j)) 0 + 32)
    (nonzero : word u (addr j) 28 ≠ 0)
    (right : Span (word u (addr (2*j+1)) 0) 32) :
    ∃ v, Steps m.image u 30 30 v ∧ Drained m s u v w j := by
  have code := seek_code m
  have lo := row.lo
  have hi := row.hi
  have span (k : Nat) (l : 1 ≤ k) (h : k < 824) : Span (addr k) 64 :=
    ⟨(frame_bounds l h).1.align,(frame_bounds l h).1.hi⟩
  have node := span j (by omega) (by omega)
  obtain ⟨inner,succ⟩ := children ⟨j,hi⟩
  have rootTest : root u = false := by rw [root,a.frame]; exact beq_eq_false_iff_ne.mpr row.nonroot
  have free : full u = false := by rw [full,field,field,a.frame,row.room]; rfl
  have branch : tip u = false := by rw [tip,field,a.frame,row.left]; exact beq_eq_false_iff_ne.mpr inner
  obtain ⟨t,visit,here,frame,keep⟩ := TopSeek.seek code a.pc (a.frame.symm ▸ node)
  simp only [seekPC,seekCost,rootTest,free,branch,Bool.false_eq_true,if_false] at visit here
  have same (k : Nat) : field t k = word u (addr j) k := by
    rw [field,frame,a.frame,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  obtain ⟨p,run,next,c⟩ := TopSeek.join code here (by rw [frame,a.frame]; exact node)
  have pending : TopSeek.live t = true := by rw [TopSeek.live,same]; exact bne_iff_ne.mpr nonzero
  have base := c.frame
  simp only [joinCost,joinPC,pending,Bool.true_or,if_true] at run next base
  have old := keep.trans c.toKept
  have lazy : batch p = false := by rw [batch,old.regs _ (by decide),a.mode]; rfl
  have draw : p.getReg .x9 = addr (2*j+1) := by
    rw [c.drawn,TopSeek.draw,same,same,row.left,step]; exact succ
  have opp : p.getReg .x8 = addr (2*j) := by
    rw [c.partner,other,same,same,row.left,step]; exact BitVec.add_zero _
  have count := c.step.trans ((same 24).trans step)
  obtain ⟨x,check,atScan,d⟩ := TopSeek.range code next
    (by rw [opp]; exact span _ (by omega) (by omega))
    (by rw [draw]; exact span _ (by omega) (by omega))
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at check atScan
  have off : displacement p = 0#64 := by rw [displacement,count]; rfl
  have ptr : x.getReg .x20 = word u (addr (2*j+1)) 0 := by
    rw [d.drawPtr,current,startAt,first_eq,draw,off,BitVec.add_zero,word,word,MachineState.getMem,
      MachineState.getMem,old.mem]
  have stop : x.getReg .x22 = p.getReg .x16 := by
    rw [d.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,opp,off,BitVec.add_zero,c.bit,c.cursor,same,same,step,cur,
      word,word,MachineState.getMem,MachineState.getMem,old.mem]
    rfl
  obtain ⟨y,load,test,copy,nodeEq,n,_,cursor,_,_,last⟩ := scan code atScan (by rw [ptr]; exact right)
  have py := nodeEq.trans (d.frame.trans (base.trans (frame.trans a.frame)))
  have cy := n.trans (d.step.trans count)
  have empty : (slot y 0).ult (y.getReg .x22) = false := by
    rw [slot,cursor,d.cursor,last,stop]; simp [BitVec.ult]
  obtain ⟨v,skip,pc,out,_⟩ := exhausted_range code test (by rw [py]; exact node)
    (n := 0) (fun i hi => by omega) empty
  have stored := out.stored
  rw [stateAddr,py,incWord,cy] at stored
  have kept := (old.trans d.toKept).trans copy
  have regs : RegsPreserved scratch u v :=
    kept.regs.trans out.regs (fun _ hx => hx) (fun _ hx => hx)
  have read (q : Word) (ne : q ≠ addr j + 24) :=
    (out.keep q (by rw [stateAddr,py]; exact ne)).trans (congrFun kept.mem q)
  have bounds := frame_bounds (j := j) (by omega) (by omega)
  have heap : LiveHeap s v ((addr j+24) :: w) := by
    refine ⟨(read _ (bounds.1.ne 24 0x2008 (by decide) (by decide)).symm).trans a.live.tree,?_,?_⟩
    · intro i hi
      refine Eq.trans ?_ (a.live.regs i hi)
      simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact regs _ (by decide)
    · intro q low high safe
      simp only [List.mem_cons,not_or] at safe
      exact (read q safe.1).trans (a.live.keep q low high safe.2)
  refine ⟨v,(((visit.trans run).trans check).trans load).trans skip,
    ⟨pc,out.frame.trans py,(regs _ (by decide)).trans a.mode,?_,heap⟩,?_,?_,read,regs⟩
  · simp only [List.mem_cons,not_or]
    refine ⟨?_,a.link⟩
    intro e
    have eq := congrArg BitVec.toNat e
    have h1 := bounds.2
    have n24 : (24 : Word).toNat = 24 := rfl
    rw [BitVec.toNat_add_of_lt (by omega)] at eq
    change 0xb2000 = _ at eq
    omega
  · change (extractWord32 (v.getMem (addr j+24)) 0).zeroExtend 64 = 2
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]; rfl
  · change (extractWord32 (v.getMem (addr j+24)) 1).zeroExtend 64 = 0
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl

/-- After STEP advances, ask for the next record of the same left
child. This descent requires no fresh-list hypothesis on the parent. -/
theorem Drained.down (d : Drained m s u v w j) (row : DrawRow u j) :
    ∃ x, Steps m.image v 18 18 x ∧ Seeking m s x ((addr j+24) :: w) (2*j) ∧ Kept v x := by
  have same (i : Word) (ne : i ≠ 24) := d.keep (addr j+i)
    (fun eq => ne ((BitVec.add_right_inj _).mp eq))
  have stable : DrawRow v j := by
    refine ⟨row.lo,row.hi,by rw [d.regs .x6 (by decide)]; exact row.nonroot,?_,?_⟩
    · change ((extractWord32 (v.getMem (addr j+0)) 1).zeroExtend 64).ult
        ((extractWord32 (v.getMem (addr j+8)) 0).zeroExtend 64) = true
      rw [same 0 (by decide),same 8 (by decide)]
      exact row.room
    · change (extractWord32 (v.getMem (addr j+16)) 0).zeroExtend 64 = _
      rw [same 16 (by decide)]
      exact row.left
  exact stable.down d.toSeeking d.step rfl d.cursor

#print axioms Drained.down
#print axioms DrawRow.down
#print axioms DrawRow.drain
end Alias29.U2752.HT3.Launch.Group
