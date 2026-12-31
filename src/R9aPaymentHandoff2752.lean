import R9aPaymentBank2752
import SignLogIssueStages2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (Report Picked HeadWord HeadFrame)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix treeRun)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {y : ℕ} {d w u s t : MachineState}
open Attached.Route (row_eq cursor_eq)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (AddressStages)
open scoped Classical

/-- The high memory protected by the actual handoff contains both banks. -/
theorem protectedBanks {r k : ℕ} {pairs : Lower.Pairs}
    (a : Attached.Inputs l r k pairs s) (hand : Attached.Handoff l r k pairs s t) :
    highFrame s t := by
  intro q hq
  have room : k ≤ 32 := Nat.le_trans (Nat.le_add_right _ _) a.room
  have safe : Lower.Protected (lower l) k q := by
    have := Lower.dst_nat room
    refine ⟨.inr (by omega),?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e) <;> rw [e] at hq <;> cases l <;> exact absurd hq (by decide)
  have := Attached.mark_bounds l
  exact hand.frame q ⟨safe,by rintro rfl; exact absurd hq (by decide),.inr (by omega)⟩

/-- The same caller starts the path and supplies the operands for its handoff. -/
structure HandedAt (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s t : MachineState) (target : ℕ) (v z : MachineState) : Prop where
  search : Search x d w l y u s t
  one : t.getReg .x10 = 1
  tree : ∃ j, Issue.TreePath x.h l t v j ∧ j ≤ Retry.allowance x.p l
  step : handedStep x d l s target v z
  physical : ∃ a : PathWire.Stage x.p (lower l) s z, a.first = t ∧ a.last = v ∧
    Attached.Route.Handed l a ∧ sourceBounds x.p l t a.pairs ∧
    PathWire.LowerSiblings x.p (lower l) a.pairs t

theorem HandedAt.next {target : ℕ} {v z : MachineState}
    (a : HandedAt x d w l y u s t target v z) : nextReady x d w l target v :=
  ⟨s,z,a.search.entry.prior,a.step⟩

/-- Keep the actual search state on the stage used for all the head data. -/
def TracedStep (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s t : MachineState) (target : ℕ) (v z : MachineState) : Prop :=
  HandedAt x d w l y u s t target v z ∧
  ∃ a : PathWire.Stage x.p (lower l) s z, a.first = t ∧
    StageReturn x d l s a.first ∧ Picked x.p l a.pairs a.first ∧
    Attached.Route.Handed l a ∧ sourceBounds x.p l a.first a.pairs ∧
    PathWire.LowerSiblings x.p (lower l) a.pairs a.first

theorem Search.passTrace (r : Search x d w l y u s t) :
    Issue.Pass x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (fun target v => ∃ z, TracedStep x d w l y u s t target v z) (allowance l) := by
  intro rep pick actual yes
  obtain ⟨one,sub,eq⟩ := r.compare.1 yes
  obtain ⟨bank,span,head,pairs,picked,⟨bounds,call,archive⟩,slots⟩ := r.selected one
  have prev := r.entry.req.toSaved.move r.report.frame r.report.base
  have input := picked.inputs prev ((r.report.selected one).1.trans r.entry.req.cursor)
  obtain ⟨v,j,tree,price,out,mid⟩ := PathWindow.cut_framed x.h input r.report.back one
  obtain ⟨z,post,hand,fr,last,reveal,back⟩ := PathWindow.suffixCounted x.h input out mid
  have same := eq v j tree price
  have carry : readTarget z = readTarget v := by
    unfold readTarget
    rw [hand.target,out.target]
  have tab := LogCap.carry_handoff hand r.counts
  have high := protectedBanks input hand
  obtain ⟨k,pre,room⟩ := r.entry.pre
  obtain ⟨i,path,budget⟩ := r.path
  have len : j ≤ Retry.allowance x.p l := price
  have cost : k+i+j ≤ allowance l := by omega
  have full : Issue.TreePath x.h l u v (k+i+j) := ⟨(pre.trans path).trans tree.path,tree.pc⟩
  have small : allowance l ≤ CYCLE_LIMIT := by cases l <;> decide
  have result := full.result (cost.trans small)
  rw [row_eq,cursor_eq] at out
  let stage : PathWire.Stage x.p (lower l) s z :=
    ⟨t,v,pairs,prev.table,span,out,mid,reveal⟩
  have next := PathWindow.following prev hand (fr.trans last)
  refine ⟨sub,?_,?_⟩
  · dsimp only [actual]
    rw [result.1]
    exact ⟨z,⟨r,one,⟨j,tree,len⟩,⟨same,back tab,post,last,next,carry.trans same,tab,
      stage,⟨rfl,⟨r.entry.req,r.kept,call,r.top,archive⟩,picked⟩,⟨head,hand⟩,bounds,slots,
      r.top.extend (fun q lo _ => high q lo),high.next bank⟩,
      stage,rfl,rfl,⟨head,hand⟩,bounds,slots⟩,
      stage,rfl,⟨r.entry.req,r.kept,call,r.top,archive⟩,picked,⟨head,hand⟩,bounds,slots⟩
  · exact result.2.le.trans cost

theorem Search.pass (r : Search x d w l y u s t) :
    Issue.Pass x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (fun target v => ∃ z, HandedAt x d w l y u s t target v z) (allowance l) := by
  intro rep pick actual yes
  obtain ⟨sub,⟨z,h,_⟩,cost⟩ := r.passTrace yes
  exact ⟨sub,⟨z,h⟩,cost⟩

#print axioms Search.passTrace
#print axioms protectedBanks
#print axioms HandedAt.next
#print axioms Search.pass
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
