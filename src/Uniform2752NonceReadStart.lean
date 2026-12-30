import Uniform2752NonceRecur
import Uniform2752NonceIssuedPay

/-! Actual prefix and startup transfer. See NonceRun2752.md. -/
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
variable {img : Image} {h : Hash} {q : Query} {s t u : MachineState}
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

theorem throughTrace {cut : MachineState → Prop} {n : ℕ} {qs : List Query}
    (pre : Prefix im h cut s t n) (trace : TracePrefix h cut s t n qs)
    (off : q ∉ qs) (read : recurs im h q s) : recurs im h q t := by
  have a := pre 0
  have b := trace 0
  rw [Nat.zero_add] at a b
  have endAt : (evalWithAnswerFn h (selfRunUntil im cut n s)).1 = t := congrArg Prod.fst a
  rw [← endAt]
  refine throughStopped cut n ?_ read
  change q ∉ calls h (selfRunUntil SignerLog.image cut n s)
  rw [b,show calls h (selfRunUntil SignerLog.image cut 0 t) = [] from rfl,List.append_nil]
  exact off

theorem signRead {z : Signature sub.sizes}
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some z)
    (read : q ∈ queryList h (machinePrograms sub .sign (sk,m))) :
    recurs im h q (tailEntry sk m) := by
  have result : (evalWithAnswerFn h (sub.run .sign (sk,m))).output = some z := by
    simpa only [machinePrograms,evalWithAnswerFn_map] using out
  have ok : (evalWithAnswerFn h (Riscv.execute im CYCLE_LIMIT (tailEntry sk m))).exit =
      .success :=
    (sub.run_output_isSome_iff h .sign (sk,m)).mp (congrArg Option.isSome result)
  unfold machinePrograms at read
  rw [map_calls] at read
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil] at read
  intro n
  refine ⟨CYCLE_LIMIT+n,by omega,?_⟩
  rw [calls_stable h _ _ n (by rw [ok]; decide)]
  exact read

theorem throughStartup (start : Started sk m h s) (cut : CutCell p zeros q)
    (read : recurs im h q (tailEntry sk m)) : recurs im h q s := by
  have eq := start.state
  rw [startup,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at eq
  rw [← eq]
  refine throughStopped (fun v => v.pc = 0x1238) CYCLE_LIMIT ?_ read
  intro mem
  have got : q ∈ calls h (startup sk m) := by
    rw [startup,calls_bind,calls_pure,List.append_nil]
    exact mem
  have none := (start.commonCalls q got).2
  obtain ⟨j,e⟩ := cut
  rw [← e,packetRow] at none
  contradiction

theorem noHaltRead (halt : Issued.Halt im s) (read : recurs im h q s) : False := by
  obtain ⟨n,_,mem⟩ := read 0
  rw [halt_calls h halt.op halt.mode] at mem
  cases mem

#print axioms throughTrace
#print axioms signRead
#print axioms throughStartup
#print axioms noHaltRead
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
