import SignLogHeapResultAll2752
import SignLogIndexedRequest2752
import SignLogCapIssuePeel2752
import SignLogCapCountRows2752

/-! Actual lower searches at the installed root seek. See A5Reach2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (resumePC)
open Signer.Scan.Attached.Route.LowerCall (Environment End)
open Uniform2752.Digest (Place)
open SignerLog.Scan.Offers (Span pad credit totalRecords work blocks ordinary ceilings loop_steps reserve)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000

theorem rootSteps {l : Layer} {s : MachineState} (h : Hash) (p : Place)
    (pc : s.pc = resumePC l) (env : Environment l s) (zero : pad s = 0) :
    ∃ v, Span h l s v (blocks l) (ordinary l) (blocks l + ordinary l) ∧ End p l s v := by
  obtain ⟨t,span,ready,at0,frame,envt,padt,sl⟩ := root_start h pc env zero
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have tree : t.getMem 0xb2008 = (inputsOf l s).tree :=
    ready.mem 0xb2008 (by decide) (by decide) (.inr (by cases l <;> decide))
  have fits := fits_all l
  unfold Fits at fits
  have init : Ready l (inputsOf l s) t (2 * totalRecords l) (work l - (40 + rootSetup l)) := by
    refine ⟨H₀,at0,shape_zero l,links_zero l,rfl,tree,by rw [sl]; exact pos,
      le_of_eq (by rw [free_total]),?_⟩
    rw [potential_zero,sl]
    omega
  have search := offerSearch (p := p) (framed_runs l (inputsOf l s) h)
  obtain ⟨v,last,done⟩ := loop_steps search init envt (by omega) (by omega)
  refine ⟨v,(span.thenSpan last).weaken ?_ ?_ ?_,done.pre frame⟩
  · omega
  · unfold reserve
    rw [padt]
    omega
  · unfold reserve
    rw [padt]
    omega

#print axioms rootSteps
end Alias29.U2752.LogHeap.Logical.Traverse

namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Preserved)
open Uniform2752.Digest (Place Mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {p : Place} {s old decoded z tree : MachineState} {h : Hash}
    {n k i j : ℕ} {mark : Mark}

theorem installedReport (h : Hash) (req : Request LogCap.extra old decoded p n k l s)
    (tab : LogCap.Tables s) :
    ∃ t, Report LogCap.extra p l s t ∧ Preserved s t ∧ LogCap.Tables t ∧
      Span h l s t (LogCap.rowCost l).1 ((LogCap.rowCost l).2 - 3082492)
        (4 + leafSteps l + (blocks l + ordinary l)) := by
  obtain ⟨u,v,lead,built,first⟩ := builder_span req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨t,last,done⟩ := LogHeap.Logical.Traverse.rootSteps h p pc env zero
  have out := done.pre keep
  refine ⟨t,out.report extra_safe,out.frame,out.frame.counts tab,?_⟩
  obtain ⟨a,b⟩ := LogCap.accounting l
  rw [← a,← b,Nat.add_sub_cancel]
  cases l <;> exact first.thenSpan last

theorem installedSupply : LogCap.CountedSupply z tree h mark i j l := by
  intro s fs old decoded p scan sel req tab
  obtain ⟨t,out,keep,counts,span⟩ := installedReport h req tab
  refine ⟨t,out,keep,counts,?_⟩
  have seg := span.fixed.bind (b' := 0) (o' := 0) (final := Eq t)
    (fun w e => FixedSegment.next e.symm)
  simpa using seg

#print axioms installedReport
#print axioms installedSupply
end Alias29.U2752.SignerLog.Scan.Offers
