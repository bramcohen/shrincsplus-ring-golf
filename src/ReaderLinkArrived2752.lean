import ReaderLinkAdmission2752
import R9aPaymentChain2752
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Reader.Program (queryList queryList_bind queryList_pure)
open _root_.Alias29.U2752.KeygenPath (selfRunUntil selfRunUntil_sim)
open VerifierRelease (sim_calls PrefixCalls steps_calls hash_calls halt_calls calls_stable map_calls)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
variable {img : Image} {q : Query} {s t u : MachineState}
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Started startup common)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.LogCap (tailEntry ScanAt)
open _root_.Alias29.Contest (machinePrograms)
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Asked (calls calls_bind calls_pure)
variable {sk : SecretKey} {m : Message} {p : P} {zeros : Zeros p}


namespace QueryFuel
open Uniform2752.Reader.Program (queryList_cons)
variable (h : Hash)


open VerifierRelease (PrefixCalls)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)

open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)

theorem arrived_calls (past : Arrived s h t) : ∃ qs, PrefixCalls h im s t qs := by
  unfold Arrived at past
  induction past with
  | @next s eq =>
    subst s
    exact ⟨[],0,fun _ => rfl⟩
  | @steps s u n c run _ ih =>
    obtain ⟨qs,tail⟩ := ih
    exact ⟨_,(steps_calls h run).trans tail⟩
  | @hash s q op _ ih =>
    obtain ⟨qs,tail⟩ := ih
    have one := hash_calls h op.op op.mode op.valid
    rw [op.input] at one
    exact ⟨_,one.trans tail⟩
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

theorem arrived_admitted
    (done : (evalWithAnswerFn h (Riscv.execute im CYCLE_LIMIT (tailEntry sk m))).exit ≠
      .unfinished)
    (past : Arrived (tailEntry sk m) h t) (K : ℕ) : Admitted h sk m t K := by
  obtain ⟨qs,n,split⟩ := arrived_calls h past
  intro q mem
  have read : q ∈ queryList h (Riscv.execute im (K+n) (tailEntry sk m)) := by
    rw [split K]
    exact List.mem_append_right _ mem
  have large := more_fuel h (K+n) CYCLE_LIMIT (tailEntry sk m) read
  rw [Nat.add_comm (K+n) CYCLE_LIMIT,calls_stable h _ _ (K+n) done] at large
  exact initial h sk m q large

theorem issued_admitted {sig : Signature sub.sizes}
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some sig)
    (past : Arrived (tailEntry sk m) h t) (K : ℕ) : Admitted h sk m t K := by
  have result : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some sig := by
    simpa only [machinePrograms,evalWithAnswerFn_map] using out
  have ok : (evalWithAnswerFn h (Riscv.execute im CYCLE_LIMIT (tailEntry sk m))).exit =
      .success :=
    (sub.run_output_isSome_iff h .sign (sk,m)).mp (congrArg Option.isSome result)
  exact arrived_admitted h (by rw [ok]; decide) past K

theorem chain_admitted {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d w before : MachineState} {l : Layer}
    {sig : Signature sub.sizes}
    (out : evalWithAnswerFn x.h (machinePrograms sub .sign (x.sk,x.m)) = some sig)
    (past : Arrived x.entry x.h x.t) (chain : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.Chain x d w l before) :
    Admitted x.h x.sk x.m before (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l) :=
  issued_admitted x.h out (SignerLog.CapIssue.Payment.join past chain.facts.1) _

#print axioms arrived_calls
#print axioms arrived_admitted
#print axioms issued_admitted
#print axioms chain_admitted
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
