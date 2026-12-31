import Alias29RetryBlocks
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 80000
set_option maxRecDepth 3300
inductive Miss where
 | leaf
 | branch
 | suffix
 | top
 deriving DecidableEq
end Alias29.Images.Retry
