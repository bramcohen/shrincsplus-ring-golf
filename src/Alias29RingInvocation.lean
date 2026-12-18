import Alias29RingOrigin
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

open Digest Loop Retry FieldTree.Sr
noncomputable section
def height (x : Accepted) := Fields.height (Fields.coord x).2.1.val (Fields.coord x).2.2.2.val
theorem fit (x : Accepted) : Height (height x) := by
  unfold height Fields.height
  split_ifs <;> unfold Height <;> decide

variable {s n k i x t q P} {seed : BitVec 128} {v : MachineState} {y c}
theorem entryConditions (h : Start P q s n k i x t) (g : ∀ u, P u → Pre.Inputs seed u)
    (p : Pre.Prepared (st240 t) (Pre.position x) (Pre.first x) v y c) :
    Origin v seed (height x) := by
  obtain ⟨u,z,a,b,d,_⟩ := h.source
  obtain ⟨sk,sp,high⟩ := g u a
  have st : (st240 t).getReg .x2 = u.getReg .x2 := congrArg Prod.fst (d.2.2.2.2.1.trans b.2.2.1)
  have vs : v.getReg .x2 = u.getReg .x2 := (p.regs _ (by decide)).trans st
  have read (z : Word) (hz : z.toNat < 4096 ∨ 4320 ≤ z.toNat ∧ z.toNat < 4960 ∨ Pre.RO_MS ≤ z.toNat) :
      v.getMem z = t.getMem z := by
    apply p.mem
    simp only [Pre.ranges,stk,Pre.ADDR_UB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,st]
    have l := sp.2.1
    unfold MS_TAB_END at l
    unfold Pre.RO_MS at *
    omega
  have low (z : Word) (hz : z.toNat < 4096) : v.getMem z = u.getMem z :=
    (read z (.inl hz)).trans ((d.2.2.2.2.2.1 z (.inl hz)).trans (b.2.1 z hz))
  refine ⟨p.pc,?_,vs ▸ high,⟨(low _ (by decide)).trans sk.1,(low _ (by decide)).trans sk.2⟩,fit _,?_,?_⟩
  · unfold StackMS;rw [vs]
    exact ⟨sp.1,by have := sp.2.1;omega,sp.2.2⟩
  · rw [read _ (by decide),MachineState.getMem,d.2.2.2.2.2.2]
    rfl
  · apply Caller.High.keep (s:=t) (n:=Pre.RO_MS) _ (roAt h.state.data) (by decide) (by rw [ro,unpack_len];decide)
    exact fun z hz => read z (.inr (.inr hz))

structure Reached {st : MachineState} {key : BitVec 128} {h : Nat} (o : Origin st key h)
    (u : MachineState) (r : Plan.Output) (c : ExecCost) : Prop where
  initial : ∃ a b, Row (beginAt st) 46 a ∧ b.mem = a.mem ∧ RegsPreserved [.x3,.x8,.x9,.x19,.x20,.x30] a b ∧
    o.plan.Trace 45 (fun _ => 0) b u r
  calls : c.blocks = Plan.blocks h 45
  cost : Cost c 32889410 810365

theorem traverse {st : MachineState} {key : BitVec 128} {h : Nat} (o : Origin st key h) :
    SimRun Sign.image st (o.plan.rounds 45 (fun _ => 0)) 32889410 (Reached o) := by
  obtain ⟨b,j,e,l,f,a,g,m,z⟩ := o.cursor
  obtain ⟨cb,tb⟩ := Plan.limits o.size
  have r := Plan.roundsRun f
  change Amt Sign.image b _ (Plan.duration h 45) _ at r
  refine (SimRun.steps_then e r).conseq (by omega) ?_
  rintro u w c ⟨d,⟨k,hk,ks,ky,kc,tr,eq⟩,_,rfl⟩ _
  change d.blocks = Plan.blocks h 45 at eq
  refine ⟨⟨a,b,g,m,z,tr⟩,by simp only [ExecCost.add,Nat.zero_add,eq],?_⟩
  simp only [Cost,ExecCost.add,Nat.zero_add]
  omega
#print axioms entryConditions
#print axioms traverse
end
end Alias29.Images.Ring
