import SignLogOwnerReturn2752
import SignLogOwnerLayout2752
import SignPackWire
import SignLogCapIssuePeel2752
import SignLogCapIssueUnique2752

/-! From a successful typed owner return to the HALT at 0x74bc on the log image,
keeping the memory: the output bytes are the pack of the typed signature whose
fields the owner stored. This is the last piece of the successful trace of
SignLogCapIssueHalt2752 (route C in docs/reduction/SignLogCapIssueTrace2752.md). -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop packedState)
open SignerLog.Scan.TargetStages.Issue.Opening
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

/-- A successful typed owner return with its typed signature. -/
def TypedSig (s : MachineState) (k : Fin 4) (sig : Wire.Sig2752 k) : Prop :=
  ∃ (l : Height) (r n : ℕ) (p : Lower.Pairs),
    OwnerCodec.Returned l r n p s ∧ n + height l = 36 ∧
    Reveal.Opening.Ready (OwnerCodec.tip r p s) ∧ s.getMem 0x1900 = HT3.word k.val ∧
    OwnerCodec.fields l r p s = Wire.fields sig

variable {s : MachineState} {h : Hash} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem TypedSig.halt (typed : TypedSig s k sig) (h : Hash) :
    ∃ T, Arrived s h T ∧ Issued.Halt SignerLog.History.im T ∧
      readOutput sub.sizes sub.layout .sign T = Wire.pack sig := by
  obtain ⟨l,r,n,p,entry,count,ready,prof,eq⟩ := typed
  have beginRun := SignerLog.Scan.TargetStages.Issue.Opening.dispatch log_layout.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n',c,body,limit,out⟩ := SignerLog.Scan.TargetStages.Issue.Opening.selected entry
  obtain ⟨w,more,call,values,same,arg⟩ := OwnerCodec.assembled out count ready
  have valid : Signer.PackValid.Valid w.mem k :=
    Signer.PackValue.fields_valid (values.trans eq)
  obtain ⟨z,d,cycles,run,le,cap,keep,at68,temp,hold⟩ :=
    Signer.PackValid.body (k := k) call.pc (arg.trans prof) valid
  obtain ⟨y,copy,last,regs,high,frame⟩ := Signer.PackTail.transfer at68 temp
  have ret : (Signer.PackTail.returned y 1).pc = 0x74ac := by
    change y.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,call.ra]
    rfl
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have old := (((body.trans more).trans run).trans copy).trans (Signer.PackTail.accept last)
  have path := SignerLog.Scan.TargetStages.Issue.Opening.transport log_layout.opening log_layout.pack old h here ret
  let t := Signer.PackTail.returned y 1
  have fin := SignerLog.Scan.TargetStages.Issue.packed (h := h) (s := t) ret
    (show (1 : Word) ≠ 0 by decide)
  refine ⟨packedState t,arrived_of_prefix ((beginRun.trans path).trans fin),?_,?_⟩
  · exact ⟨SignerLog.Scan.TargetStages.Issue.packed_op t,rfl,rfl⟩
  · have prof' : w.getMem 0x1900 = BitVec.ofNat 64 k.val := same.trans prof
    have bytes : readBuffer t 80 2752 = Signer.PackTail.signature z :=
      Signer.PackTail.assembled (t := t) high frame
    have enc := Signer.PackValue.result (s := w) k prof' hold bytes
    have wire := enc.wire prof' (values.trans eq)
    exact wire

#print axioms TypedSig.halt
end Alias29.U2752.SignerLog.CapIssue
