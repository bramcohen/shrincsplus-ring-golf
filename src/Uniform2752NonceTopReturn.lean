import Uniform2752NonceTopWalk
import SignLogHT3LeafReturned2752
import SignLogA5JointReturn2752
import SignLogA5History2752

/-! See ReaderTopReturn2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog (image matched_blocks top_call_code code_length)
open SignerLog.HT3Return (LivePath top_blocks top_call top_path)
open SignerLog.HT3Clear (returnedPC dualTrace)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open LogCap.BootProof (Returned top_of_front pricedReturn)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem returnPrefix {h : Hash} {s t : MachineState} {n : Nat}
    (path : LivePath image h s t n) : Prefix image h returnedPC s t n := by
  induction path with
  | refl => exact .refl
  | @step s t u i n go op run _ ih =>
    rw [Nat.add_comm n 1]
    exact (Prefix.ordinary (show ¬ returnedPC s from go) op run).trans ih
  | @hash s u n go op mode valid _ ih =>
    rw [Nat.add_comm n 1]
    exact (Prefix.hash (show ¬ returnedPC s from go) op mode valid).trans ih

theorem returnLimit {sk : SecretKey} {m : Message} {h : Hash} {t : MachineState} {n : Nat}
    (path : LivePath image h (Signer.Entry.treeState (LogCap.tailEntry sk m)) t n)
    (pc : returnedPC t) : n ≤ 4416094483 := by
  obtain ⟨_,_,k,_,back,cap,priced,_⟩ := pricedReturn sk m h
  have ref := (dualTrace priced).2.1
  have a := (returnPrefix path).finish (.inl pc) (show n ≤ n+k by omega)
  have b := ref.finish (.inl back.2.1) (show k ≤ n+k by omega)
  have len : n = k := congrArg Prod.snd (a.symm.trans b)
  omega

theorem selectedTop (x : Paid) {a : Tree × Tree}
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, Returned x.sk x.m x.h x.roots t ∧ atPair t a := by
  obtain ⟨L,s,d,front,seek,path⟩ := (signer_seek x.sk x.m x.h).arrival
  have sim := walkTrees (top_blocks matched_blocks) (top_call top_call_code) seek
  obtain ⟨t,_,_,out,_,_,last⟩ := top_path x.h code_length sim (fun _ _ _ a _ => a.pc)
  have run := path.trans last
  have le := returnLimit (sk := x.sk) (m := x.m) run.live out.pc
  obtain ⟨hit,pair,chosen,kept⟩ := out.toExit.success front x.top
  obtain ⟨back,span⟩ := top_of_front (sk := x.sk) (m := x.m) (p := x.roots) out.pc chosen kept
  refine ⟨t,Returned.of_top_back back hit pair span le run.observed ?_,out.trees a got⟩
  rw [calls_root]
  exact run.trace

#print axioms returnPrefix
#print axioms returnLimit
#print axioms selectedTop
end Alias29.U2752.Top.Mem.SignerHeap
