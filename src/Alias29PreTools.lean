import Alias29PreBlocks
import Alias29TreeRound
import Alias29TreeCoefRun
import Alias29TreeLeafFrame
import Alias29TreeLeafStep
import Alias29TreeDoubleRun
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (Ret MemEqOutside)
open Alias29.Images.Tree (htN)
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
def CODE_open_pad := unpack 32 36 Sections.CODE_open_pad
shrincs_block lowCheck := symRun {} (CODE_open_pad.take 2) Sign.PC_CODE_open_pad 60
shrincs_block lowJump := symRun {} ((CODE_open_pad.drop 2).take 1) (Sign.PC_CODE_open_pad + 8#64) 60
end Alias29.Images.FieldTree.Pre
