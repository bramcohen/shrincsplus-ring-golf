import SignLogCapChildTargetReplay2752
import SignLogTreeReports2752
import SignLogPathCut2752

/-! See docs/reduction/SignLogCapChildTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Request)
open Uniform2752.SignRows (AddressStages)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (Reached)
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000

variable {sk : SecretKey} {m : Message} {h ref : Hash} {p : Place}
    {sa : Salt} {a : BitVec 256} {v s old dec : MachineState} {n k cap target : Nat}

theorem chosenBound (req : Request retryExtra old dec p n k .ht0 s)
    (report : Retry.Reports h v s .ht0 target p (0,p.2) p cap)
    (pc : (evalWithAnswerFn h (run v .ht0 target (0,p.2))).1.pc = successPC .ht0) :
    (∀ q ∈ queryTrace h (run v .ht0 target p), q ∈ queryTrace h (run v .ht0 target (0,p.2))) ∧
    readTarget (evalWithAnswerFn h (run v .ht0 target p)).1 < newCT 0 := by
  obtain ⟨t,_,_,back,hit,_,_⟩ := report
  obtain ⟨one,cover,agree⟩ := hit pc
  obtain ⟨u,_,j,_,path,cost,out,_⟩ := PathWindow.report_cut h req back one
  refine ⟨cover,?_⟩
  rw [← agree u j path cost,path_target out]
  exact Nat.mod_lt _ (by decide : 0 < newCT 0)

def OwnerReturn (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256)
    (ref : Hash) (p : Place) : Prop :=
  ∃ old dec s n k cap, Request retryExtra old dec p n k .ht0 s ∧
    Retry.Reports (rowHash p .ht0 ref) (evalWithAnswerFn ref (launch sk m)) s .ht0
      (rowTarget sk m sa a ref p .ht0) p (0,p.2) p cap

theorem ownerTargetBound
    (reach : Uniform2752.GiveUp.LogRows.Reached 0 p (S sk m sa a) ref)
    (back : OwnerReturn sk m sa a ref p) :
    ((S sk m sa a).r1 ref p).2.2 < newCT 0 := by
  obtain ⟨old,dec,s,n,k,cap,req,report⟩ := back
  obtain ⟨cover,small⟩ := chosenBound req report (ownerBasePC reach)
  have eq := carriedLeaf (.branch p.2) (fun x => (x,p.2)) 0 p.1 .ht0
    ((S sk m sa a).r2 ref p).2.2 sk m ref cover
  exact eq.trans_lt small

end
end Alias29.U2752.SignerLog.Scan.TargetStages
