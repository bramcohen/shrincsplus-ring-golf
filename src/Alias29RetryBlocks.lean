import Alias29HotSelect
import Alias29ReadWords
import Alias29CallBlocks
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def c240 := window CODE_sg_start 240 1
shrincs_block b240 := symRun {} c240 5056#64 2
def c241 := window CODE_sg_start 241 1
shrincs_block b241 := symRun {} c241 5060#64 2
def c242 := window CODE_sg_start 242 1
shrincs_block b242 := symRun {} c242 5064#64 2
def c243 := window CODE_sg_start 243 1
shrincs_block b243 := symRun {} c243 5068#64 2
def c244 := window CODE_sg_start 244 2
shrincs_block b244 := symRun {} c244 5072#64 3
def c246 := window CODE_sg_start 246 2
shrincs_block b246 := symRun {} c246 5080#64 3
def c248 := window CODE_sg_start 248 10
shrincs_block b248 := symRun {} c248 5088#64 11
def c258 := window CODE_sg_start 258 2
shrincs_block b258 := symRun {} c258 5128#64 3
def c260 := window CODE_sg_start 260 11
shrincs_block b260 := symRun {} c260 5136#64 12
def c271 := window CODE_sg_start 271 3
shrincs_block b271 := symRun {} c271 5180#64 4
def c274 := window CODE_sg_start 274 2
shrincs_block b274 := symRun {} c274 5192#64 3
def c276 := window CODE_sg_start 276 1
shrincs_block b276 := symRun {} c276 5200#64 2
def c277 := window CODE_sg_start 277 3
shrincs_block b277 := symRun {} c277 5204#64 4
def c280 := window CODE_sg_start 280 1
shrincs_block b280 := symRun {} c280 5216#64 2
def c281 := window CODE_sg_start 281 3
shrincs_block b281 := symRun {} c281 5220#64 4
end Alias29.Images.Retry
