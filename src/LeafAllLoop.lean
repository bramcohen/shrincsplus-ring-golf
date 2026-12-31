import LeafAllChain
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
variable {m : Mode} {s t u : MachineState} {h : Hash} {f k d : Nat}
def chainSteps (m : Mode) (k d n : Nat) :=
 (22 + 46*k)*n + Fold.total (instr m) d n
def chainCycles (m : Mode) (k d n : Nat) :=
 (25 + 67*k)*n + Fold.total (ordinary m) d n + Fold.total calls d n * ORACLE_QUERY_RISCV_CYCLES
def instructions (m : Mode) := if m = .sign then 40260 else 35535
def residual (m : Mode) := if m = .sign then 44401 else 39676
theorem chain_prices (m : Mode) :
  Fold.total (instr m) 0 22 = instructions m ∧
  Fold.total (ordinary m) 0 22 = residual m ∧ Fold.total calls 0 22 = 923 := by
 cases m <;> decide +kernel
end Alias29.U2752.LeafAll
