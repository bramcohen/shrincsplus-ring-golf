import Alias29PreTools
import Alias29SrBatch
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
abbrev TAG_H_WOTS : Nat := 4
def wireHWots (layer tree leaf ctrL : Nat) (left right : Node) : Query :=
 mkQuery 1 (by decide) fun w =>
  if w = 0 then BitVec.ofNat 64 (
   TAG_H_WOTS +
   (layer % 16) * 2 ^ 8 +
   (leaf % 4096) * 2 ^ 12 +
   (ctrL % 2 ^ 24) * 2 ^ 24 +
   nodeHiBit left * 2 ^ 48 +
   nodeHiBit right * 2 ^ 49)
  else if w = 1 then BitVec.ofNat 64 tree
  else if w = 2 then nodeLo0 left
  else if w = 3 then nodeLo1 left
  else if w = 4 then nodeLo0 right
  else if w = 5 then nodeLo1 right
  else 0
namespace Fold
end Fold
end Alias29.Images.FieldTree.Sr
