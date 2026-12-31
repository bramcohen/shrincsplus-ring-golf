import Alias29PkCalls
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup ShrincsGolfCandidate.S2795.Scheme
set_option maxRecDepth 4600
set_option maxHeartbeats 215000
set_option linter.unusedSimpArgs false
def mergeCode := unpack 32 20 Sections.CODE_hash_merge_m
shrincs_block m0 := symRun {} (mergeCode.take 18) 4096#64 20
end Alias29.Images.Pk
