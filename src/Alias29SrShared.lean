import Alias29SrSpec
import Alias29TreeDouble
import Alias29TreeCoefRun
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrShared
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree
set_option maxRecDepth 8000
example : MS_TAB = srTabLo ∧ MS_TAB_END = srTabHi := ⟨rfl, rfl⟩
example : MS_ENT_END = srEntHi ∧ MS_SB = srEntHi := ⟨rfl, rfl⟩
structure Tab where
 tip0 : Nat
 R : Nat
 few : Bool
 w : Nat → Nat → Word
 eb : Nat → Nat
 lb : Nat → Nat
 ub : Nat → Nat
 bt : Nat → Nat
 cap : Nat → Nat
 F : Nat
 tb : Nat
 hp : Nat
 x2 : Word
 inp : Nat → Node × Node
namespace Tab
variable (T : Tab)
end Tab
variable {image : Image} {α β : Type} {s t : MachineState}
end Alias29.Images.FieldTree.Sr
end E1SrShared
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
end Alias29.Images.FieldTree.Sr
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
end Alias29.Images.FieldTree.Sr
