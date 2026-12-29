import SignLogOwnerTransport2752
import SignLogOwnerDispatch2752
import SignPackValid

/-! From a successful typed owner return to the stopped pack status
test on the failure-log image. See SignLogOwnerReturn2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t u v : MachineState} {h : Hash} {i j b : ℕ}

def Typed (s : MachineState) : Prop :=
  ∃ (l : Height) (r n : ℕ) (p : Lower.Pairs) (k : Fin 4) (sig : Wire.Sig2752 k),
    OwnerCodec.Returned l r n p s ∧ n + height l = 36 ∧
    Reveal.Opening.Ready (OwnerCodec.tip r p s) ∧ s.getMem 0x1900 = HT3.word k.val ∧
    OwnerCodec.fields l r p s = Wire.fields sig

structure Layout (im : Image) : Prop where
  dispatch : Branches im
  opening : Windows im
  pack : CodeAt im 0x621c Pack.strip

variable {im : Image}

theorem Typed.path (shared : Layout im) (typed : Typed s) (h : Hash) :
    ∃ t n, Prefix im h ownerStop s t n ∧ n ≤ 84842 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  obtain ⟨l,r,k,p,idx,sig,entry,count,ready,prof,eq⟩ := typed
  have beginRun := dispatch shared.dispatch l s h entry.pc entry.ok
  obtain ⟨u,n,c,body,limit,out⟩ := selected entry
  obtain ⟨w,more,call,values,_,arg⟩ := OwnerCodec.assembled out count ready
  have valid : Signer.PackValid.Valid w.mem idx :=
    Signer.PackValue.fields_valid (values.trans eq)
  obtain ⟨z,d,cycles,run,le,cap,keep,high,temp,_⟩ :=
    Signer.PackValid.body (k := idx) call.pc (arg.trans prof) valid
  obtain ⟨y,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
  have ret : (Signer.PackTail.returned y 1).pc = 0x74ac := by
    change y.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,call.ra]
    rfl
  have here : Next (dispatched l s) := by
    refine Or.inl (Or.inl ?_)
    change pathPC (OwnerPath.entry l) = true
    cases l <;> decide
  have old := (((body.trans more).trans run).trans copy).trans (Signer.PackTail.accept last)
  have path := transport shared.opening shared.pack old h here ret
  have heightBound : height l ≤ 6 := by cases l <;> decide
  refine ⟨_,_,beginRun.trans path,by omega,ret,?_⟩
  exact (show (1 : Word) ≠ 0 by decide)

#print axioms Typed.path
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
