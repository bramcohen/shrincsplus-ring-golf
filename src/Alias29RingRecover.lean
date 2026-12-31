import Alias29RingBoundary
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option Elab.async false
set_option maxHeartbeats 25000
set_option maxRecDepth 1200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr
abbrev unspill.res : Result := eval% ((symRun {} (part 220 4) (pc 220) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem unspill : (symRun {} (part 220 4) (pc 220) 60) = some unspill.res := Eq.refl (some unspill.res)
#print axioms unspill
abbrev invoke.res : Result := eval% ((symRun {} (part 224 16) (pc 224) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem invoke : (symRun {} (part 224 16) (pc 224) 60) = some invoke.res := Eq.refl (some invoke.res)
#print axioms invoke

theorem restored (s : MachineState) :
    (stack s).getMem (s.getReg .x2 + 18446744073709551504#64) = s.getReg .x25 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551512#64) = s.getReg .x26 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551520#64) = s.getReg .x27 := by
  exact ⟨spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551504#64⟩) (e:=.reg .x25) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551512#64⟩) (e:=.reg .x26) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551520#64⟩) (e:=.reg .x27) (os:=[]) rfl trivial⟩

variable {s t : MachineState} {key : BitVec 128} {h : Nat} {o : Origin s key h} {z : Plan.Output} {c : ExecCost}
theorem Reached.recover (e : Reached o t z c) :
    t.getMem (t.getReg .x2) = s.getReg .x25 ∧ t.getMem (t.getReg .x2 + 8#64) = s.getReg .x26 ∧
      t.getMem (t.getReg .x2 + 16#64) = s.getReg .x27 := by
  have q (x : Word) (h : back x) : t.getMem (s.getReg .x2+x) = (stack s).getMem (s.getReg .x2+x) := by
    apply e.frame
    have l := (off o.sp x h).2.1
    have high := o.sp.2.1
    unfold MS_TAB_END at high
    simp only [regions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  rw [e.sp,BitVec.add_assoc,BitVec.add_assoc,q _ (by unfold back;decide),q _ (by unfold back;decide),
    q _ (by unfold back;decide)]
  exact restored s
theorem Reached.leave (e : Reached o t z c) :
    ∃ v, Steps Sign.image t 7 7 v ∧ v.pc = pc 224 ∧ v.getReg .x8 = BitVec.ofNat 64 altBuf ∧
    v.getReg .x18 = s.getMem 4368#64 ∧ v.getReg .x21 = BitVec.ofNat 64 (2^h) ∧
    v.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
    v.getReg .x25 = s.getReg .x25 ∧ v.getReg .x26 = s.getReg .x26 ∧ v.getReg .x27 = s.getReg .x27 ∧
    v.mem = t.mem := by
  obtain ⟨p,a,b,f,_⟩ := e.root
  have r := run 217 3 Ring.leave (by decide) _ p (by simp only [Result.toState_getMem,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval, Result.toState_getReg,RegFile.get,memEval,Ring.leave.res,and_true,true_and];rw [f.src];decide)
  have u := run 220 4 unspill (by decide) _ (show (Ring.leave.res.toState t).pc = pc 220 from rfl) (by
    simp only [Result.toState_getMem,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval, Result.toState_getReg,RegFile.get,memEval,unspill.res,and_true,true_and]
    simp only [Ring.leave.res,E.eval,BitVec.add_zero,e.sp,BitVec.add_assoc]
    exact ⟨(off o.sp _ (by unfold back;decide)).1,(off o.sp _ (by unfold back;decide)).1,
      (off o.sp _ (by unfold back;decide)).1⟩)
  obtain ⟨g,y,k⟩ := e.recover
  refine ⟨_,r.trans u,rfl,a,?_,?_,?_,g,y,k,rfl⟩
  · change t.getMem (t.getReg .x10+272#64) = _
    rw [f.src];exact e.meta 4368 (by decide) (by decide)
  · change (t.getReg .x21 >>> (1:Nat)) = _
    rw [b]
    rcases (show h=4 ∨ h=5 ∨ h=6 by have := o.size;unfold Height at this;omega) with rfl|rfl|rfl <;> decide
  · change t.getReg .x2 + 32#64 = _
    rw [e.sp,BitVec.add_assoc];rfl
#print axioms Reached.leave
end Alias29.Images.Ring
