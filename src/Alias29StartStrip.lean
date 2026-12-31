import Alias29PkQueries
import Alias29StartDiv
import Alias29StartBlocks
namespace Alias29.Images.Startup
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
abbrev PC_SG_strip := 17356#64
def CODE_SG_strip := window Hot.packed 3315 7
shrincs_block stripIn := symRun {} ((CODE_SG_strip.drop 0).take 4) (PC_SG_strip + BitVec.ofNat 64 (4*0)) 60
shrincs_block stripOut := symRun {} ((CODE_SG_strip.drop 4).take 3) (PC_SG_strip + BitVec.ofNat 64 (4*4)) 60
end Alias29.Images.Startup
