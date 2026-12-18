import Alias29ColumnSeed
import Alias29ColumnInit
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 140000
set_option maxRecDepth 2900

attribute [local irreducible] ShrincsGolf.Riscv.execute
theorem matchRun (h : Hash) (sub : Submission) (p : Program) (i : ShrincsGolf.Input sub.sizes p) :
    calls h (machinePrograms sub p i) = calls h (execute (sub.image p) CYCLE_LIMIT (initialState sub p i)) := by
  unfold machinePrograms
  rw [calls_map]
  have generic {A B : Type} (t : OracleComp HashSpec A) (f : A → B) :
      calls h (t >>= fun x => pure (f x)) = calls h t := by
    rw [calls_bind,calls_pure,add_zero]
  exact generic (B:=RunResult (ShrincsGolf.Output sub.sizes p)) (execute (sub.image p) CYCLE_LIMIT (initialState sub p i)) (fun execution : Execution =>
    ⟨if execution.exit = .success then some (readOutput sub.sizes sub.layout p execution.state) else none,
      execution.cycles,execution.compressions⟩)

#print axioms matchRun
end Alias29.Images.KeyFloor
