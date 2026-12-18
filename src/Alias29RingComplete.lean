import Alias29RingSwitch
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

open FieldTree.Sr (Amt)
namespace Batch
def total (p : Batch) := 28+(p.width*p.cost+8)
def visits (p : Batch) := p.width*(p.cap+1)
def work (p : Batch) := sweep p p.width 0
structure Complete (p : Batch) (s t : MachineState) (z : Values) (k n : Nat) : Prop where
  finish : ∃ a b j, RegsPreserved enterClob s a ∧ a.mem = s.mem ∧
    Ready p a 0 b z j n ∧ Switched b p t
  calls : n = p.visits

variable {s t : MachineState} {p : Batch} {h k n : Nat} {z : Values}
theorem complete (f : Before p h s) (hp : p.slot = pos p.layer) :
    Amt Sign.image s p.work p.total (Complete p s) := by
  obtain ⟨a,j,r,hj,l,g,m⟩ := enter f
  refine Amt.steps r hj hj ?_
  have e := sweepRun p.width l (Nat.zero_add _)
  refine SimRun.then_steps_var (M:=8) e ?_
  rintro b v c ⟨q,hq,cs,cy,cc,w⟩ _
  have a9 := (w.span.regs .x9 (by decide)).trans ((g _ (by decide)).trans f.index)
  have a8 := (w.span.regs .x8 (by decide)).trans ((g _ (by decide)).trans f.ptr)
  obtain ⟨u,d,sw⟩ := moveBuffers w.loop a9 a8 hp
  refine ⟨_,_,_,le_rfl,d,q+8,by omega,?_,?_,?_,⟨a,b,q,g,m,?_,sw⟩,?_⟩
  · simp only [ExecCost.add];omega
  · simp only [ExecCost.add,Nat.add_zero];omega
  · simp only [ExecCost.add,Nat.add_zero];exact cc
  · exact w
  · exact w.calls

theorem Complete.frame (e : Complete p s t z k n) :
    MemEqOutside ((p.dst,p.out p.width)::slots p.slot) s t := by
  obtain ⟨a,b,j,_,m,w,r⟩ := e.finish
  intro x hx
  have q := w.span.changed x (by simpa [out] using hx)
  unfold MachineState.getMem at *
  rw [r.mem,q,m]
theorem Complete.facts (e : Complete p s t z k n) :
    (t.pc = if p.layer=0 then pc 217 else pc 63) ∧
    t.getReg .x19 = BitVec.ofNat 64 p.dst ∧ t.getReg .x20 = BitVec.ofNat 64 p.src ∧
    t.getReg .x30 = BitVec.ofNat 64 (8192+32*p.layer) ∧
    t.getReg .x8 = BitVec.ofNat 64 (5176+8*p.layer) ∧
    t.getReg .x9 = BitVec.ofNat 64 p.layer + 18446744073709551615#64 ∧
    t.getReg .x3 = 131#64 ∧ t.getReg .x23 = 2049#64 ∧ Port t p.hdr ∧
    t.getReg .x21 = BitVec.ofNat 64 p.width := by
  obtain ⟨a,b,j,_,_,w,r⟩ := e.finish
  obtain ⟨o,x,l,d,v,y⟩ := w.loop.port
  refine ⟨r.start,r.src,r.dst,r.slot,r.ptr,r.idx,(r.reg _ (by decide)).trans w.loop.rad,
    (r.reg _ (by decide)).trans w.loop.lim,
    ⟨(r.reg _ (by decide)).trans o,(r.reg _ (by decide)).trans x,(r.reg _ (by decide)).trans l,(r.reg _ (by decide)).trans d,
      by rw [MachineState.getMem,r.mem];exact v,by rw [MachineState.getMem,r.mem];exact y⟩,
    (r.reg _ (by decide)).trans w.loop.width⟩
theorem Complete.here (e : Complete p s t z k n) {j : Nat} (l : j < p.width) :
    Here t p.dst j (z.data j) := by
  obtain ⟨a,b,i,_,_,w,r⟩ := e.finish
  exact moveHere ⟨p.valid l,w.data _ (by omega) l⟩ r.mem
theorem Complete.outside (e : Complete p s t z k n) (a : Word)
    (h : a.toNat < 4096 ∨ 4192 ≤ a.toNat ∧ a.toNat < 8192 ∨ 0xc8040 ≤ a.toNat)
    (hi : p.out p.width ≤ 0xc8040) : t.getMem a = s.getMem a := by
  apply e.frame
  have := p.good.1
  have := p.good.2.1
  have := p.lo
  simp only [slots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega
#print axioms complete
end Batch
end Alias29.Images.Ring
