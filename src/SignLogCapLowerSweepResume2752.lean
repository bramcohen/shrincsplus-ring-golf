import SignLogCapLowerSweepStep2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh)
open LogHeads.Scan (Suffix Held)
open TopSeek (first Kept)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layer} {p : Place} {s t u : MachineState}
    {step j n k m : ℕ} {d y : Word} {xs : List Word}

theorem Pending.ready (a : Pending p l step j n k m s xs d) :
    ∃ t, Steps SignerLog.image s 19 19 t ∧ Kept s t ∧ OnScan l step t ∧
      t.getReg .x20 = record l k (step/2) ∧ Sweep p l step j n k m t xs d ∧
      Suffix t (live l j n) xs d := by
  obtain ⟨ps,ends,left⟩ := a.peer
  obtain ⟨qs,rest,right⟩ := a.draw
  obtain ⟨t,run,keep,scan,ptr,lft,rgt,tail⟩ :=
    reload left right a.pc a.state a.root a.held a.base a.lt
  have e : ExceptRoot s t := fun w _ => congrFun keep.mem w
  refine ⟨t,run,keep,scan,ptr,⟨⟨ps,ends,lft⟩,⟨qs,rest,rgt⟩,
    (keep.regs .x3 (by decide)).trans a.ctrl,?_,a.lt,
    fun x hx => e.linked (a.trail x hx)⟩,tail.toSuffix⟩
  simp only [first,MachineState.getMem,keep.mem]
  exact a.base

theorem prepend (keep : Kept s t) (tr : Transfer t u) :
    Transfer s u :=
  ⟨tr.base.trans (keep.regs .x2 (by decide)), tr.saved.trans (congrFun keep.mem _),
    tr.count.trans (congrFun keep.mem _),fun x hx => (tr.frame x hx).trans (congrFun keep.mem _)⟩

theorem Pending.offer (a : Pending p l step j n k m s (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 38 ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l t ∧
      ExceptRoot s t ∧ (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
      ∀ h u, Again h l t u → Pending p l step j n k m u xs d := by
  obtain ⟨v,run,keep,scan,ptr,start,suf⟩ := a.ready
  obtain ⟨t,c,back,cost,tr,pad,stop,e,regs,again⟩ := start.hit scan ptr suf
  exact ⟨t,_,run.trans back,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),stop,
    fun w hw => (e w hw).trans (congrFun keep.mem _),
    fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),again⟩

theorem Pending.advance (a : Pending p l step j n k m s [] d) (small : step+1 < 2^32) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 37 ∧ t.pc = seekPC l ∧
      RootFresh t 0x92040 (step+1) ∧ (∃ ps ends, Resident l j n t ps ends) ∧
      (∃ qs rest, Resident l k m t qs rest) ∧ ExceptRoot s t ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
      ∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z := by
  obtain ⟨v,run,keep,scan,_,start,suf⟩ := a.ready
  obtain ⟨ps,ends,left⟩ := start.peer
  obtain ⟨qs,rest,right⟩ := start.draw
  obtain ⟨t,c,back,cost,pc,fresh,lft,rgt,e,tr,pad,regs⟩ :=
    scan.advance small left right suf
  refine ⟨t,_,run.trans back,by omega,pc,fresh,⟨ps,ends,lft⟩,⟨qs,rest,rgt⟩,
    fun w hw => (e w hw).trans (congrFun keep.mem _),prepend keep tr,
    pad.trans (congrFun keep.mem _),?_⟩
  intro z hz
  exact (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h)))

#print axioms Pending.ready
#print axioms Pending.offer
#print axioms Pending.advance
end Alias29.U2752.LogHeap.Meter
