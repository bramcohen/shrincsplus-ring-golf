import Alias29ColumnSeed
import Alias29ColumnInit
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 140000
set_option maxRecDepth 2900

attribute [local irreducible] ShrincsGolf.Riscv.execute
theorem early (s t u : MachineState) (a b : Nat)
    (A : Steps Keygen.image s 41 a t) (B : Steps Keygen.image t 40 b u) (P : Ready 0 u)
    (h : Hash) (n : Nat) : 3 ≤ calls h (execute Keygen.image (n+15+40+41) s) := by
  rw [A.execute (n+15+40),calls_map,B.execute (n+15),calls_map]
  exact P.floor h n

#print axioms early
end Alias29.Images.KeyFloor
