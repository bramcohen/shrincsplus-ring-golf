import WordMem
import TopSeekRows
import TopSeekPartner

/-! Returning the first child to an ordinary STEP-zero draw. The partner
cursor equals its limit, independently of the sibling START value. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {im : Image} {b p : Word} {u v : MachineState}

/-- Only the parent's STEP/CUR doubleword can change. -/
structure AfterZero (p : Word) (u v : MachineState) : Prop where
  frame : v.getReg .x4 = p
  mode : v.getReg .x7 = 0
  step : word v p 24 = 1
  cursor : word v p 28 = 0
  keep : ∀ q, q ≠ p + 24 → v.getMem q = u.getMem q
  regs : RegsPreserved scratch u v

/-- Reload the child and parent, read the drawn label, reject the empty
range and return directly to seek. This covers the shared instruction
slices of the top, middle and owner loops. -/
theorem Shared.zero_draw (c : Shared im b) (pc : u.pc = loc b 18)
    (mode : u.getReg .x7 = 0) (parent : field u 20 = p) (step : word u p 24 = 0)
    (childOK : Span (u.getReg .x4) 64) (parOK : Span p 64)
    (sibOK : Span (u.getReg .x4 ^^^ 64) 64)
    (record : Span (word u (u.getReg .x4) 0) 32) :
    ∃ v, Steps im u 21 21 v ∧ v.pc = b ∧ AfterZero p u v := by
  obtain ⟨a,up,atRow,old,atParent,child,sib,count,which,cur⟩ :=
    c.resume pc childOK (by rw [parent]; exact parOK) sibOK
  rw [parent,step] at count which
  have base := atParent.trans parent
  have idle : a.getReg .x7 = 0 := (old.regs _ (by decide)).trans mode
  have read (q : Word) : a.getMem q = u.getMem q := congrFun old.mem q
  obtain ⟨x,row,atScan,draw⟩ := c.range atRow
    (by rw [sib]; exact sibOK) (by rw [child]; exact childOK)
  have lazy : batch a = false := by rw [batch,idle]; rfl
  simp only [rowCost,rowPC,lazy,Bool.false_and,Bool.false_eq_true,if_false] at row atScan
  have ptr : x.getReg .x20 = word u (u.getReg .x4) 0 := by
    rw [draw.drawPtr,current,startAt,first_eq,child,displacement,count,word,word,read]
    simp
  have stop : x.getReg .x22 = a.getReg .x16 := by
    rw [draw.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),
      limit,startAt,sib,displacement,count,which,cur,first,first,read]
    simp [side]
  obtain ⟨y,load,atTest,copy,node,n,_,cursor,_,_,last⟩ :=
    c.scan atScan (by rw [ptr]; exact record)
  have py := node.trans (draw.frame.trans base)
  have cy := n.trans (draw.step.trans count)
  have empty : (slot y 0).ult (y.getReg .x22) = false := by
    rw [slot,cursor,draw.cursor,last,stop]
    simp [BitVec.ult]
  obtain ⟨v,skip,dest,store,_⟩ := c.exhausted_range atTest
    (by rw [py]; exact parOK) (n := 0) (fun i hi => by omega) empty
  have state := store.stored
  rw [stateAddr,py,incWord,cy] at state
  have kept := (old.trans draw.toRow.toKept).trans copy
  have regs : RegsPreserved scratch u v :=
    kept.regs.trans store.regs (fun _ hx => hx) (fun _ hx => hx)
  refine ⟨_, ((up.trans row).trans load).trans skip,dest,store.frame.trans py,
    (regs _ (by decide)).trans mode,?_,?_,?_,regs⟩
  · change (extractWord32 (v.getMem (p + 24)) 0).zeroExtend 64 = 1
    rw [state,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    rfl
  · change (extractWord32 (v.getMem (p + 24)) 1).zeroExtend 64 = 0
    rw [state,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  · intro q ne
    exact (store.keep q (by rw [stateAddr,py]; exact ne)).trans (congrFun kept.mem q)

end Alias29.U2752.TopSeek
