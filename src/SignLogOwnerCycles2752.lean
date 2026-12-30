import SignLogOwnerStatus2752
import SignPackRun

/-! Selected owner termination independent of the pack result.
See SignLogOwnerCycles2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {im : Image} {s t : MachineState} {h : Hash} {post : MachineState → Prop}
  {l : Height} {r k n c : ℕ} {p : Lower.Pairs}

theorem pack_segment (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h post u 0 3)
    (start : Next s) (prefixRun : Steps Signer.image s n c t)
    (pc : t.pc = 0x621c) (ra : t.getReg .x1 = 0x74ac) :
    FixedSegment im h post s 0 (c+80439) := by
  obtain ⟨u,d,f,body,_,cap,save,site⟩ := Signer.PackRun.body pc
  rcases site with fail | ⟨high,_,_,_,_,temp,_⟩
  · have ret : (Signer.PackTail.returned u 0).pc = 0x74ac := by
      change u.getReg .x1 &&& ~~~1#64 = _
      rw [save,ra]
      rfl
    have old := (prefixRun.trans body).trans (Signer.PackTail.refuse fail)
    have run := opening_steps shared old h start ret
    exact (FixedSegment.steps run (status_fail code reject ret rfl)).weaken le_rfl (by omega)
  · obtain ⟨v,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
    have ret : (Signer.PackTail.returned v 1).pc = 0x74ac := by
      change v.getReg .x1 &&& ~~~1#64 = _
      rw [regs .x1 (by decide),save,ra]
      rfl
    have old := ((prefixRun.trans body).trans copy).trans (Signer.PackTail.accept last)
    have run := opening_steps shared old h start ret
    have finish : FixedSegment im h post (Signer.PackTail.returned v 1) 0 4 :=
      status_pass code ret (show (1 : Word) ≠ 0 by decide)
    exact (FixedSegment.steps run finish).weaken le_rfl (by omega)

theorem selected_segment (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h post u 0 3)
    (back : OwnerCodec.Returned l r k p s) (count : k + height l = 36)
    (ready : Reveal.Opening.Ready (OwnerCodec.tip r p s)) :
    FixedSegment im h post s 0 84945 := by
  have beginRun := dispatch_steps shared.dispatch l s back.pc back.ok
  obtain ⟨u,d,f,body,_,limit,out⟩ := selected_cost back
  obtain ⟨w,more,call,_⟩ := OwnerCodec.assembled out count ready
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have tail := pack_segment shared code reject here (body.trans more) call.pc call.ra
  have heightBound : height l ≤ 6 := by cases l <;> decide
  exact (FixedSegment.steps beginRun tail).weaken le_rfl (by omega)

#print axioms pack_segment
#print axioms selected_segment
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
