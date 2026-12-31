import Mathlib.Data.List.GetD
import Alias29SrShared
import Alias29SrHash
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrChain
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {T : Tab}
shrincs_block kdS := symRun {} (CODE_ms_kids.take 14) 0x1000#64 14
shrincs_block apS := symRun { noAlias := true } (CODE_ms_append.take 13) 0x1000#64 13
shrincs_block pr1 := symRun {} (CODE_ms_pair.take 6) 0x1000#64 9
shrincs_block pr2 := symRun {} ((CODE_ms_pair.drop 6).take 3) 0x1000#64 3
shrincs_block nx1 := symRun { noAlias := true } (CODE_ms_next_pair.take 4) 0x1000#64 4
shrincs_block nx2 := symRun {} ((CODE_ms_next_pair.drop 5).take 4) 0x1000#64 9
shrincs_block nx3 := symRun {} ((CODE_ms_next_pair.drop 9).take 1) 0x1000#64 1
shrincs_block nx4 := symRun {} ((CODE_ms_next_pair.drop 10).take 4) 0x1000#64 4
shrincs_block nx5 := symRun {} ((CODE_ms_next_pair.drop 15).take 2) 0x1000#64 2
end Alias29.Images.FieldTree.Sr
end E1SrChain
