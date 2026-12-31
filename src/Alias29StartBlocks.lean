import Alias29RetryProgram
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def c0 := window CODE_sg_start 0 10
shrincs_block b0 := symRun { noAlias := true } c0 4096#64 11
def c10 := window CODE_sg_start 10 1
shrincs_block b10 := symRun { noAlias := true } c10 4136#64 2
def c11 := window CODE_sg_start 11 14
shrincs_block b11 := symRun { noAlias := true } c11 4140#64 15
def c25 := window CODE_sg_start 25 11
shrincs_block b25 := symRun { noAlias := true } c25 4196#64 12
def c36 := window CODE_sg_start 36 8
shrincs_block b36 := symRun { noAlias := true } c36 4240#64 9
def c44 := window CODE_sg_start 44 5
shrincs_block b44 := symRun { noAlias := true } c44 4272#64 6
def c49 := window CODE_sg_start 49 21
shrincs_block b49 := symRun { noAlias := true } c49 4292#64 22
def c70 := window CODE_sg_start 70 11
shrincs_block b70 := symRun { noAlias := true } c70 4376#64 12
end Alias29.Images.Startup
