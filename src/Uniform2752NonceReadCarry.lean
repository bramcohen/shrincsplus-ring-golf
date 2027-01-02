import Uniform2752NonceReadPath
import R9aPaymentChain2752

/-! See NonceRun2752.md. -/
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (recurs)
variable {q : Query}
noncomputable section

theorem Search.readPass (r : Search x d w l y u s t) (read : recurs image x.h q t) :
    Issue.Pass x.h x.v u l y (baseAt x.p l) (chosenAt x.p l)
      (fun target v => ∃ z, HandedAt x d w l y u s t target v z ∧
        recurs image x.h q v ∧ recurs image x.h q z) (allowance l) := by
  intro rep pick actual yes
  obtain ⟨one,sub,eq⟩ := r.compare.1 yes
  obtain ⟨bank,span,head,pairs,picked,⟨bounds,call,archive⟩,slots⟩ := r.selected one
  have prev := r.entry.req.toSaved.move r.report.frame r.report.base
  have input := picked.inputs prev ((r.report.selected one).1.trans r.entry.req.cursor)
  obtain ⟨v,j,tree,price,out,mid,rv⟩ := PathWindow.readCut read input r.report.back one
  obtain ⟨z,post,hand,fr,last,reveal,back,rz⟩ := PathWindow.readSuffix rv input out mid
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
      stage,⟨rfl,⟨r.entry.req,r.kept,call,r.top,archive,⟨i,path⟩⟩,picked⟩,⟨head,hand⟩,bounds,slots,
      r.top.extend (fun q lo _ => high q lo),high.next bank⟩,
      stage,rfl,rfl,⟨head,hand⟩,bounds,slots⟩,rv,rz⟩
  · exact result.2.le.trans cost

theorem Search.readCarry (r : Search x d w l (input x l) u s t)
    (read : recurs image x.h q t) (hit : (result x l).2.1 = true) :
    ∃ z, HandedAt x d w l (input x l) u s t (result x l).2.2 (treeRun x.h u l).1 z ∧
      recurs image x.h q (treeRun x.h u l).1 ∧ recurs image x.h q z := by
  cases l with
  | ht2 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun c => (0,0,c,x.p.2.2.2)) 0 x.p.2.2.1 .ht2 0 (r.readPass read) hit).1
  | ht1 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun b => (0,b,x.p.2.2)) 0 x.p.2.1 .ht1 (input x .ht1) (r.readPass read) hit).1
  | ht0 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun a => (a,x.p.2)) 0 x.p.1 .ht0 (input x .ht0) (r.readPass read) hit).1

#print axioms Search.readPass
#print axioms Search.readCarry
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
