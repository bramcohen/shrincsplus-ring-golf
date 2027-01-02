import SignLogLowerReturnPrice2752
import SignLogHeapOppTip2752
import SignLogRetainedSuccess2752

/-! A successful callback is a view of the occupied heap records.
The result tag includes the final heap so both model runs can use it. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Signer.Scan.Attached (Layer lower resultPC)
open Signer.Scan.Attached.Route (Picked)
open Signer.Scan.Attached.Route.LowerCall (parent link Again Preserved slots)
open Signer.Scan.Stores.UpperOffer (Snapshot query)
open Signer.Scan.Stores.UpperOffer.Callback (Completed Back)
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Retry (SameCells)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrame SelectedUpper)
open SignerLog.Scan.Offers (RootAction last_bonus pad reserve)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v b : MachineState} {k j : ℕ} {qs : List Query}

structure Won (l : Layer) (I : Inputs) (G : Heap) (t : MachineState) : Prop where
  pc : t.pc = resultPC l
  one : t.getReg .x10 = 1
  base : t.getReg .x2 = 0x18d0
  links : Links l G
  view : ∃ s, RootHit l I G s ∧ View s t
  digits : ∀ i, i < Signer.Scan.Attached.count l →
    (Signer.Scan.Reveal.digit t i).toNat < Signer.Scan.Attached.width l i

def FinishAt (h : Hash) (l : Layer) (I : Inputs) (tag : Option Heap) (t : MachineState) : Prop :=
  match tag with
  | none => t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = 0x18d0
  | some G => Won l I G t ∧ SelectedUpper h l t

theorem wonOfCallback (r : RootHit l I G s) (lk : Links l G)
    (act : RootAction h l s u t k) (done : Completed (parent l) u t (h (query (parent l) u)))
    (back : Back (parent l) t 1) (p : Place) : Won l I G t := by
  have tr := trail_congr (trail_pairs p r lk) act.same.1 act.same.2
  refine ⟨back.1.trans (link l),back.2,done.base,lk,⟨s,r,?_,?_,?_⟩,(tr.picked done back).digits⟩
  · exact (congrArg Snapshot.left done.snapshot).trans (act.same.1 .x17)
  · exact (congrArg Snapshot.right done.snapshot).trans (act.same.1 .x18)
  · intro q high
    obtain ⟨away,ne⟩ := high_away high
    exact (done.frame q away ne).trans (act.same.mem q)

theorem Won.shared (a : Won l I G t) (b : Won l I G v) (p : Place) :
    ∃ pairs, Picked p l pairs t ∧ Picked p l pairs v ∧ SameCells l p t v pairs := by
  obtain ⟨s,rs,vt⟩ := a.view
  obtain ⟨u,ru,vv⟩ := b.view
  obtain ⟨pairs,pt,pv,same,_⟩ := opp rs ru a.links vt vv p
  exact ⟨pairs,⟨pt.left,pt.right,pt.trail,a.digits⟩,
    ⟨pv.left,pv.right,pv.trail,b.digits⟩,same⟩

theorem Won.shared_chosen (a : Won l I G t) (b : Won l I G v) (p : Place) :
    ∃ pairs, Picked p l pairs t ∧ Picked p l pairs v ∧
      let ptr := Lower.chosen (lower l) (Signer.Scan.Attached.Route.row p l) 0 pairs
      t.getMem ptr = v.getMem ptr ∧ t.getMem (ptr + 8) = v.getMem (ptr + 8) := by
  obtain ⟨s,rs,vt⟩ := a.view
  obtain ⟨u,ru,vv⟩ := b.view
  obtain ⟨pairs,pt,pv,_,low,high⟩ := opp_with_chosen rs ru a.links vt vv p
  exact ⟨pairs,⟨pt.left,pt.right,pt.trail,a.digits⟩,⟨pv.left,pv.right,pv.trail,b.digits⟩,low,high⟩

structure FinishRun (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState)
    (tag : Option Heap) (qs : List Query) (t : MachineState) : Prop where
  path : ∃ i, Prefix SignerLog.image h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s t i ∧
    TracePrefix h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s t i qs ∧ i ≤ roundRoom l H s
  frame : Preserved s t
  banks : BankFrame s t
  result : FinishAt h l I tag t

theorem SearchSpan.fail (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (ne : G.active ≠ 1) :
    ∃ u, FinishRun l I h H s none qs u := by
  rcases r.result with ⟨real,pc,_⟩ | hit
  · obtain ⟨z,path,tr,ret,zero,sp,mem⟩ := SignerLog.Scan.Offers.miss h
      (pc.trans (missPC_eq l)) real.regs.control r.caller.env.link
    have trace := r.trace.trans tr
    rw [List.append_nil] at trace
    exact ⟨z,⟨k+3,r.path.trans path,trace,r.missRoom paid ne⟩,
      r.transfer.frame.trans (fun q _ => congrFun mem q),
      r.banks.trans (fun q _ _ => congrFun mem q),
      show FinishAt h l I none z from ⟨ret,zero,sp.trans r.caller.env.state⟩⟩
  · exact (ne hit.act).elim

theorem SearchSpan.finish {tag : Option Heap} (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1) (act : RootAction h l t u v j)
    (out : FinishAt h l I tag v) :
    FinishRun l I h H s tag (qs ++ [query (parent l) t]) v := by
  have small : pad u < 14 := by
    unfold pad
    rw [act.same.mem]
    exact r.caller.small
  have eq : reserve u = reserve t := by unfold reserve pad; rw [act.same.mem]
  have last : j ≤ 175 + reserve t := by
    rw [← eq]
    exact act.cost.trans (Nat.add_le_add_left (last_bonus small) _)
  exact ⟨⟨k+j,r.path.trans act.path,r.trace.trans act.trace,r.lastRoom paid root last⟩,
    r.transfer.frame.trans act.frame,r.banks.trans act.banks,out⟩

#print axioms FinishAt
#print axioms wonOfCallback
#print axioms Won.shared
#print axioms Won.shared_chosen
#print axioms SearchSpan.fail
#print axioms SearchSpan.finish
end Alias29.U2752.LogHeap.Logical.Traverse
