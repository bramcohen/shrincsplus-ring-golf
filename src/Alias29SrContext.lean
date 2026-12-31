import Alias29SrShared
import Alias29Cycles
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Tree (htHeight htDeep)
open Startup
def mTop (l : Nat) := [898520,1064219,1328199,1,722181].getD l 1
abbrev KIND_H_HT := 2
abbrev KIND_BGS_NODE := 5
abbrev KIND_BGS_MERKLE := 6
end Alias29.Images.FieldTree.Sr
