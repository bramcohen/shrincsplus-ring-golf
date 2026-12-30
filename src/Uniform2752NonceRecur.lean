import ReaderPassingExit2752
import Uniform2752KeygenLaunch

/-! Stopped-run simulation gives an actual query prefix. See NonceRun2752.md. -/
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

def recurs (img : Image) (h : Hash) (q : Query) (s : MachineState) : Prop :=
  ∀ n : ℕ, ∃ k ≥ n, q ∈ queryList h (Riscv.execute img k s)

theorem throughCalls {xs : List Query} (path : PrefixCalls h img s t xs)
    (off : q ∉ xs) (read : recurs img h q s) : recurs img h q t := by
  obtain ⟨i,split⟩ := path
  intro n
  obtain ⟨k,le,mem⟩ := read (n+i)
  rw [show k = k-i+i by omega,split,List.mem_append] at mem
  exact ⟨k-i,by omega,mem.resolve_left off⟩

theorem throughSteps {i c : ℕ} (path : Steps img s i c t)
    (read : recurs img h q s) : recurs img h q t :=
  throughCalls (steps_calls h path) (by simp) read

theorem selfSim (x : OracleComp HashSpec Execution) :
    ExecSim (fun _ _ _ _ => True) x x := by
  induction x using OracleComp.inductionOn with
  | pure a => exact .pure trivial
  | query_bind a f ih => exact .query_bind ih

theorem stoppedQueries (img : Image) (h : Hash) (stop : MachineState → Prop)
    (s : MachineState) (n k : ℕ) (le : n ≤ k) :
    let x := selfRunUntil img stop n s
    let y := evalWithAnswerFn h x
    queryList h (Riscv.execute img k s) =
      queryList h x ++ queryList h (Riscv.execute img (k-y.2.steps) y.1) := by
  have sim := selfRunUntil_sim img stop n s k le
    (fun r => Riscv.execute img (k-r.2.steps) r.1) (fun _ _ _ _ => True)
    (by
      rintro t a c ⟨rfl,_⟩ _
      exact selfSim _)
  have eq := sim_calls sim h
  rw [queryList_bind] at eq
  exact eq

theorem throughStopped (stop : MachineState → Prop) (n : ℕ)
    (off : q ∉ queryList h (selfRunUntil img stop n s)) (read : recurs img h q s) :
    recurs img h q (evalWithAnswerFn h (selfRunUntil img stop n s)).1 := by
  intro a
  let y := evalWithAnswerFn h (selfRunUntil img stop n s)
  obtain ⟨k,le,mem⟩ := read (a+n+y.2.steps)
  have eq := stoppedQueries img h stop s n k (by omega)
  rw [eq,List.mem_append] at mem
  exact ⟨k-y.2.steps,by omega,mem.resolve_left off⟩

#print axioms throughCalls
#print axioms throughSteps
#print axioms selfSim
#print axioms stoppedQueries
#print axioms throughStopped
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
