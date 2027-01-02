import ReaderLinkTopCalls2752
import ReaderLinkLastPayment2752
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (seed)
open Alias29.Images.FieldTree (Node)
open Signer.Scan
open Signer.TopTokens (mark)
open SignerLog (image sub)
open SignerLog.Log (LOG)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.PathWindow (Quiet slice slice_at slice_run)
open SignerLog.Scan.TargetStages (common)
open SignerLog.Scan.TargetStages.CapSeed (common_seed)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState}


open SignerLog.HT3Clear (dualTrace returnedPC)
open SignerLog.Scan.TargetStages (startup)
open Alias29.U2752.Top (root scanFull)

theorem startup_list (m : Message) (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    calls h (startup sk m) = calls h (root scanFull sk) ++ [seed (tailEntry sk m)] := by
  obtain ⟨r,t,n,first,walk,cap,path,_⟩ := pricedReturn sk m h
  obtain ⟨boot,top,qs,tr,stopTrace⟩ := dualTrace path
  have room : n ≤ CYCLE_LIMIT := cap.trans (by decide +kernel)
  have pc : returnedPC t := walk.2.1
  have state : (evalWithAnswerFn h (topCall sk m)).1 = t :=
    congrArg Prod.fst (top.finish (.inl pc) room)
  have list : calls h (topCall sk m) = qs := stopTrace.finish (.refl _) pc room
  obtain ⟨hit,chosenPairEq,safe⟩ := topAgreement sk m h p pair
  rw [state] at hit chosenPairEq
  rw [list] at safe
  obtain ⟨chosen,log,words,span,_⟩ := jointHit sk m h r t n first walk cap boot hit
  rw [chosenPairEq] at chosen
  have ret : Returned sk m h p t :=
    ⟨walk.2.1,hit,chosen,chosenPairEq,log,words,span,n,qs,by omega,boot,tr,safe⟩
  obtain ⟨d,price,_,_⟩ := ret.boot
  have limit := price.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := boot_before_scan d.pc (by omega)
  have frame : BootFrame (tailEntry sk m) t h p (bootRun sk m h).1 := by rw [same]; exact d
  obtain ⟨_,_,start⟩ := startup_first d.pc limit frame.state frame.counter frame.paid
  obtain ⟨u,j,bound,_,queries,post,_⟩ :=
    from_choice (input := (sk,m)) h chosen chosenPairEq log words span
  have logs := ((((enter_quiet sk m).sound h).2.trans tr).trans
    ((leave_quiet ret.pc hit).sound h).2).trans queries
  have small : 4 + n + 1 + (j + 3619) ≤ CYCLE_LIMIT := by
    have : 4416150000 ≤ CYCLE_LIMIT := by decide +kernel
    omega
  have done : either u := .inl post.pc
  rw [start,← installed_top_list sk m h,list]
  simpa only [List.nil_append,List.append_nil] using! logs.finish (.refl _) done small

#print axioms startup_list
end
end Alias29.U2752.LogCap.BootProof
