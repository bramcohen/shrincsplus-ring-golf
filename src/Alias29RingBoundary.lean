import Alias29RingRoot
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr
variable {s t : MachineState} {key : BitVec 128} {h : Nat} {o : Origin s key h} {z : Plan.Output} {c : ExecCost}
def regions := [(4096,4192),(5184,5552),(8192,9688),(0xa8000,0xc8040)]
theorem Reached.frame (e : Reached o t z c) : MemEqOutside regions (stack s) t := by
  obtain ⟨a,b,f,m,_,g⟩ := e.initial
  intro q l
  simp only [regions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at l
  have n (i : Nat) (hi : i < 46) : q ≠ addr i := by
    rintro rfl
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*i < 2^64 by omega)] at l
    omega
  have k : b.getMem q = a.getMem q := by rw [MachineState.getMem,m];rfl
  rw [g.outside _ (by omega),k,f.other _ n]
  have aa : q ≠ 4096#64 := by rintro rfl;exact absurd l.1 (by decide)
  have bb : q ≠ 4112#64 := by rintro rfl;exact absurd l.1 (by decide)
  change (if q=4112#64 then 0#64 else if q=4096#64 then header ((stack s).getMem 4320#64) else (stack s).getMem q) = _
  rw [if_neg bb,if_neg aa]

theorem Reached.retain (e : Reached o t z c) : MemEqOutside (stk s 112::regions) s t := by
  intro q l
  simp only [List.forall_mem_cons] at l
  exact (e.frame _ l.2).trans ((pushed s o.pcOk o.sp).2 q (by simpa using l.1))

theorem Reached.sp (e : Reached o t z c) : t.getReg .x2 = s.getReg .x2 + 18446744073709551504#64 := by
  obtain ⟨a,b,f,_,r,g⟩ := e.initial
  rw [g.regs _ (by decide),r _ (by decide),f.regs _ (by decide)]
  rfl

theorem Reached.meta (e : Reached o t z c) (i : Nat) (l : 4320 ≤ i) (u : i ≤ 4376) :
    t.getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) := by
  have := o.sp.2.1
  unfold MS_TAB_END at this
  apply e.retain
  simp only [regions,stk,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Reached.root (e : Reached o t z c) :
    t.pc = pc 217 ∧ t.getReg .x19 = BitVec.ofNat 64 altBuf ∧
    t.getReg .x21 = BitVec.ofNat 64 (width h 0) ∧ Port t o.plan.hdr ∧
    ∀ i, i < width h 0 → Here t altBuf i ((z 0).data i) := by
  obtain ⟨_,_,_,_,_,g⟩ := e.initial
  exact g.left
#print axioms Reached.frame
#print axioms Reached.sp
end Alias29.Images.Ring
