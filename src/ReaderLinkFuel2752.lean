import Uniform2752NonceReadStart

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

private theorem fault_empty {i : Instruction} (hf : fetch img s = some i)
    (ne : i ≠ .base .ECALL) (hs : ordinaryStep s i = none) (fuel : Nat) :
    queryList h (Riscv.execute img (fuel+1) s) = [] := by
  cases i with
  | base j => cases j <;> first | exact absurd rfl ne | simp_all [Riscv.execute]
  | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
  | sraiw rd rs sh => simp [Riscv.execute, hf, hs]


theorem more_fuel (n extra : ℕ) (s : MachineState)
    (read : q ∈ queryList h (Riscv.execute img n s)) :
    q ∈ queryList h (Riscv.execute img (n+extra) s) := by
  classical
  induction n generalizing s with
  | zero =>
    change q ∈ ([] : List Query) at read
    cases read
  | succ n ih =>
    rw [show n+1+extra = n+extra+1 by omega]
    rcases hf : fetch img s with _ | i
    · simp [Riscv.execute,hf,queryList_pure] at read
    rcases Classical.em (i = .base .ECALL) with eq | ne
    · subst i
      by_cases mode : s.getReg .x5 = 0#64
      · cases ok : hashArgumentsValid s with
        | false => simp [Riscv.execute,hf,mode,ok,queryList_pure] at read
        | true =>
          rw [execute_hash n hf mode ok,queryList_cons,map_calls,List.mem_cons] at read
          rw [execute_hash (n+extra) hf mode ok,queryList_cons,map_calls,List.mem_cons]
          exact read.imp_right (ih _)
      · by_cases stop : s.getReg .x5 = 1#64
        · rw [halt_calls h hf stop] at read
          cases read
        · simp [Riscv.execute,hf,mode,stop,queryList_pure] at read
    rcases hs : ordinaryStep s i with _ | t
    · rw [fault_empty h hf ne hs] at read
      cases read
    rw [execute_ordinary n hf hs,map_calls] at read
    rw [execute_ordinary (n+extra) hf hs,map_calls]
    exact ih t read

theorem signer_recurs (read : q ∈ queryList h (machinePrograms sub .sign (sk,m))) :
    recurs im h q (tailEntry sk m) := by
  unfold machinePrograms at read
  rw [map_calls] at read
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil] at read
  intro n
  exact ⟨CYCLE_LIMIT+n,by omega,more_fuel h CYCLE_LIMIT n (tailEntry sk m) read⟩

theorem signer_prefix {cut : MachineState → Prop} {n : ℕ} {qs : List Query}
    (pre : Prefix im h cut (tailEntry sk m) t n)
    (trace : TracePrefix h cut (tailEntry sk m) t n qs)
    (read : q ∈ queryList h (machinePrograms sub .sign (sk,m))) :
    q ∈ qs ∨ recurs im h q t := by
  by_cases mem : q ∈ qs
  · exact .inl mem
  · exact .inr (throughTrace pre trace mem (signer_recurs h read))

#print axioms fault_empty
#print axioms more_fuel
#print axioms signer_recurs
#print axioms signer_prefix
end QueryFuel
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
