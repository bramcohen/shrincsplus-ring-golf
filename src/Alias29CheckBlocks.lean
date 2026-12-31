import Alias29Reloc
import Alias29Sections
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
variable {im : Image} {base : Word}
def c0 := window CODE_check_hmsg 0 7
shrincs_block b0 := symRun {} c0 4096#64 8
def c1 := window CODE_check_hmsg 7 4
shrincs_block b1 := symRun {} c1 4096#64 5
def c2 := window CODE_check_hmsg 11 4
shrincs_block b2 := symRun {} c2 4096#64 5
def c3 := window CODE_check_hmsg 15 9
shrincs_block b3 := symRun {} c3 4096#64 10
def c4 := window CODE_check_hmsg 24 32
shrincs_block b4 := symRun {} c4 4096#64 33
def c5 := window CODE_check_hmsg 56 4
shrincs_block b5 := symRun {} c5 4096#64 5
def c6 := window CODE_check_hmsg 60 4
shrincs_block b6 := symRun {} c6 4096#64 5
def c7 := window CODE_check_hmsg 64 6
shrincs_block b7 := symRun {} c7 4096#64 7
def c8 := window CODE_check_hmsg 70 5
shrincs_block b8 := symRun {} c8 4096#64 6
def c9 := window CODE_check_hmsg 75 5
shrincs_block b9 := symRun {} c9 4096#64 6
def c10 := window CODE_check_hmsg 80 5
shrincs_block b10 := symRun {} c10 4096#64 6
def c11 := window CODE_check_hmsg 85 6
shrincs_block b11 := symRun {} c11 4096#64 7
def c12 := window CODE_check_hmsg 92 1
shrincs_block b12 := symRun {} c12 4096#64 2
end Alias29.Images.Check
