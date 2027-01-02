import Uniform2752ReaderProgram
import EvaluatedExecuteStable
import Alias29Sim
import Alias29ColumnContest
import VerifierReferenceExit

/-! Prefix lists of actual verifier requests, including the fuel cutoff.
See ReaderPassingQueries2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Reader.Program (queryList queryList_bind queryList_cons queryList_pure)
open Alias29.Contest (machinePrograms)
open Alias29.U2752 (images2752 images2752_verify_finished)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
noncomputable section

variable (h : Hash) {im : Image} {s t u : MachineState} {xs ys : List Query}

theorem map_calls {α β : Type} (f : α → β) (p : OracleComp HashSpec α) :
    queryList h (f <$> p) = queryList h p := by
  rw [map_eq_bind_pure_comp, queryList_bind, Function.comp_apply, queryList_pure, List.append_nil]

def PrefixCalls (im : Image) (s t : MachineState) (qs : List Query) : Prop :=
  ∃ i : Nat, ∀ fuel, queryList h (Riscv.execute im (fuel+i) s) =
    qs ++ queryList h (Riscv.execute im fuel t)

theorem steps_calls {k c : Nat} (p : Steps im s k c t) : PrefixCalls h im s t [] := by
  refine ⟨k,fun fuel => ?_⟩
  rw [p.execute fuel, map_calls, List.nil_append]

theorem hash_calls (hf : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 0)
    (ok : hashArgumentsValid s = true) :
    PrefixCalls h im s (writeHash s (h (hashInput s))) [hashInput s] := by
  refine ⟨1,fun fuel => ?_⟩
  simp only [execute_hash fuel hf mode ok, queryList_cons, map_calls, List.cons_append, List.nil_append]

theorem halt_calls (hf : fetch im s = some (.base .ECALL)) (mode : s.getReg .x5 = 1#64)
    (n : Nat) : queryList h (Riscv.execute im n s) = [] := by
  cases n with
  | zero => rfl
  | succ n => rw [execute_halt n hf mode, queryList_pure]

private theorem fault_calls {i : Instruction} (hf : fetch im s = some i)
    (ne : i ≠ .base .ECALL) (hs : ordinaryStep s i = none) (fuel : Nat) :
    queryList h (Riscv.execute im (fuel+1) s) = [] := by
  cases i with
  | base j => cases j <;> first | exact absurd rfl ne | simp_all [Riscv.execute]
  | word op rd rs1 rs2 => simp [Riscv.execute, hf, hs]
  | sraiw rd rs sh => simp [Riscv.execute, hf, hs]

theorem calls_stable (n : Nat) (s : MachineState) (extra : Nat)
    (done : (evalWithAnswerFn h (Riscv.execute im n s)).exit ≠ .unfinished) :
    queryList h (Riscv.execute im (n+extra) s) = queryList h (Riscv.execute im n s) := by
  classical
  induction n generalizing s with
  | zero =>
    rw [evaluated_execute_zero] at done
    exact absurd rfl done
  | succ n ih =>
    rw [show n+1+extra = n+extra+1 by omega]
    rcases hf : fetch im s with _ | i
    · simp [Riscv.execute,hf]
    rcases Classical.em (i = .base .ECALL) with eq | ne
    · subst i
      by_cases mode : s.getReg .x5 = 0#64
      · cases ok : hashArgumentsValid s with
        | false => simp [Riscv.execute,hf,mode,ok]
        | true =>
          rw [evaluated_hash_step h n hf mode ok, Execution.charge_exit] at done
          rw [execute_hash (n+extra) hf mode ok, execute_hash n hf mode ok,
            queryList_cons, queryList_cons, map_calls, map_calls, ih _ done]
      · by_cases stop : s.getReg .x5 = 1#64
        · rw [halt_calls h hf stop, halt_calls h hf stop]
        · simp [Riscv.execute,hf,mode,stop]
    rcases hs : ordinaryStep s i with _ | t
    · rw [fault_calls h hf ne hs, fault_calls h hf ne hs]
    rw [evaluated_ordinary_step h n hf hs, Execution.charge_exit] at done
    rw [execute_ordinary (n+extra) hf hs, execute_ordinary n hf hs,
      map_calls, map_calls, ih t done]

variable {h}

theorem PrefixCalls.trans (a : PrefixCalls h im s t xs) (b : PrefixCalls h im t u ys) :
    PrefixCalls h im s u (xs ++ ys) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i+j,fun n => ?_⟩
  rw [show n+(i+j) = n+j+i by omega, hi, hj, List.append_assoc]

theorem PrefixCalls.verify {input : ShrincsGolf.Input images2752.sizes .verify}
    (a : PrefixCalls h (images2752.image .verify) (initialState images2752 .verify input) t xs)
    (hf : fetch (images2752.image .verify) t = some (.base .ECALL))
    (mode : t.getReg .x5 = 1#64) :
    queryList h (machinePrograms images2752 .verify input) = xs := by
  obtain ⟨i,hi⟩ := a
  unfold machinePrograms
  rw [map_calls]
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil]
  rw [← calls_stable h _ _ i (images2752_verify_finished h input), hi,
    halt_calls h hf mode, List.append_nil]

#print axioms map_calls
#print axioms steps_calls
#print axioms hash_calls
#print axioms halt_calls
#print axioms fault_calls
#print axioms calls_stable
#print axioms PrefixCalls.trans
#print axioms PrefixCalls.verify
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
