import HT3LaunchGroupSide2752

/-! Compare one pending left label with a completed right record.
The first match and one-slot exhaustion take the same number of steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {s u v : MachineState}
  {w ws : List Word} {j : Nat} {l r key : Word}

structure Compared (m : Mode) (v z : MachineState) (j : Nat) (l r : Word) : Prop where
  frame : z.getReg .x4 = addr j
  mode : z.getReg .x7 = 0
  regs : RegsPreserved scratch v z
  keep : ∀ q, q ≠ addr j + 24 → z.getMem q = v.getMem q
  outcome :
    (label v r = label v l ∧ SiblingPair m v z (addr j) l r ∧ word z (addr j) 24 = 1) ∨
    (label v r ≠ label v l ∧ z.pc = seek m ∧ word z (addr j) 24 = 2 ∧ word z (addr j) 28 = 0)

theorem Built.compare (b : Built m s u v w ws (2*j+1) r) (a : Waiting v j l key) (lo : 2 ≤ j) :
    ∃ z, Steps m.image v 25 25 z ∧ Compared m v z j l r := by
  have lim := b.bounds.2
  have hi : j < 412 := by omega
  have child := (frame_bounds (j := 2*j+1) (by omega) lim).1
  have other := (frame_bounds (j := 2*j) (by omega) (by omega)).1
  have par := (frame_bounds (j := j) (by omega) (by omega)).1
  have sib : v.getReg .x4 ^^^ 64 = addr (2*j) := by
    rw [b.frame]; exact (siblings ⟨j,hi⟩).2
  have parent : field v 20 = addr j := by
    rw [b.parent,show (2*j+1)/2 = j by omega]
  have left : Span l 32 := ⟨a.slot.2.2,(slot_span a.slot).hi⟩
  have right : Span r 32 := ⟨b.slot.2.2,(slot_span b.slot).hi⟩
  have node : Span (addr j) 64 := ⟨par.align,par.hi⟩
  have drawn : Span (v.getReg .x4) 64 := by rw [b.frame]; exact ⟨child.align,child.hi⟩
  have sibling : Span (v.getReg .x4 ^^^ 64) 64 := by rw [sib]; exact ⟨other.align,other.hi⟩
  by_cases same : label v r = label v l
  · have draw : ReturningRight m v (addr j) l r :=
      ⟨b.pc,b.mode,parent,a.step,by rw [sib]; exact a.start,by rw [b.frame]; exact b.start,
        same,drawn,sibling,node,left,right⟩
    obtain ⟨z,run,pair⟩ := draw.pair
    exact ⟨z,run,pair.frame,pair.mode,pair.regs,pair.keep,.inl ⟨same,pair,pair.step.trans a.step⟩⟩
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  obtain ⟨t,up,pc,old,frame,draw,opp,step,side,cursor⟩ :=
    resume code b.pc drawn (by rw [parent]; exact node) sibling
  rw [parent,a.step] at step side
  rw [sib,first_eq,a.start] at cursor
  have lazy : batch t = false := by rw [batch,old.regs _ (by decide),b.mode]; rfl
  obtain ⟨x,row,here,d⟩ := TopSeek.range code pc (by rw [opp]; exact sibling) (by rw [draw]; exact drawn)
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row here
  have offset : displacement t = 0#64 := by rw [displacement,step]; rfl
  have pos : x.getReg .x20 = r := by
    rw [d.drawPtr,current,startAt,first_eq,draw,b.frame,offset,BitVec.add_zero,word,
      MachineState.getMem,old.mem]
    exact b.start
  have stop : x.getReg .x22 = l + 32 := by
    rw [d.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,first_eq,opp,sib,offset,BitVec.add_zero,side,word,MachineState.getMem,old.mem]
    exact congrArg (· + (32 : Word)) a.start
  obtain ⟨y,load,test,copy,yp,st,_,cur,_,read,last⟩ := scan code here (by rw [pos]; exact right)
  have frameEq := yp.trans (d.frame.trans (frame.trans parent))
  have count := st.trans (d.step.trans step)
  have base := cur.trans (d.cursor.trans cursor)
  have bound := last.trans stop
  have first : TopSeek.slot y 0 = l := by rw [TopSeek.slot,base]; exact BitVec.add_zero _
  have endEq : TopSeek.slot y 1 = l + 32 := by rw [TopSeek.slot,base]; rfl
  have kept := (old.trans d.toKept).trans copy
  have skipped : Skipped y 1 := by
    intro i h
    have eq : i = 0 := by omega
    subst i
    refine ⟨?_,?_⟩
    · rw [Present,first,bound]
      refine ⟨?_,left⟩
      have top := a.slot.2.1
      have n : (32 : Word).toNat = 32 := rfl
      rw [BitVec.ult,decide_eq_true_eq,BitVec.toNat_add_of_lt (by omega),n]
      omega
    · rw [read,pos,first,label,label,word,word,MachineState.getMem,MachineState.getMem,
        kept.mem,d.mem,old.mem]
      exact same
  obtain ⟨z,skip,endPc,out,_⟩ := exhausted_range code test (by rw [frameEq]; exact node)
    skipped (by rw [endEq,bound]; simp [BitVec.ult])
  have stored := out.stored
  rw [stateAddr,frameEq,incWord,count] at stored
  have regs : RegsPreserved scratch v z :=
    kept.regs.trans out.regs (fun _ h => h) (fun _ h => h)
  refine ⟨z,((up.trans row).trans load).trans skip,out.frame.trans frameEq,
    (regs _ (by decide)).trans b.mode,regs,?_,.inr ⟨same,endPc,?_,?_⟩⟩
  · intro q ne
    exact (out.keep q (by rw [stateAddr,frameEq]; exact ne)).trans (congrFun kept.mem q)
  · change (extractWord32 (z.getMem (addr j+24)) 0).zeroExtend 64 = 2
    rw [stored,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]; rfl
  · change (extractWord32 (z.getMem (addr j+24)) 1).zeroExtend 64 = 0
    rw [stored,(WordMem.extractWord32_replaceWord32_same _ _).2]; rfl

#print axioms Built.compare
end Alias29.U2752.HT3.Launch.Group
