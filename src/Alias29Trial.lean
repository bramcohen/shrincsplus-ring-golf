import Alias29Blocks
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
abbrev initPC := 0x1144#64
def preload := window packed 81 29
shrincs_block boot := symRun {} preload initPC 30
end Alias29.Images.Hot
