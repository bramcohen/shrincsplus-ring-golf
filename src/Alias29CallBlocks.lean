import Alias29FieldPhysical
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
def c0 := window CODE_vf_start 25 1
shrincs_block b0 := symRun {} c0 4196#64 2
def c1 := window CODE_vf_start 26 1
shrincs_block b1 := symRun {} c1 4200#64 2
def c2 := window CODE_vf_start 27 2
shrincs_block b2 := symRun {} c2 4204#64 3
def c3 := window CODE_vf_start 97 3
shrincs_block b3 := symRun {} c3 4484#64 4
def c4 := window CODE_sg_start 213 1
shrincs_block b4 := symRun {} c4 4948#64 2
def c5 := window CODE_sg_start 214 1
shrincs_block b5 := symRun {} c5 4952#64 2
def c6 := window CODE_sg_start 215 13
shrincs_block b6 := symRun {} c6 4956#64 14
def c7 := window CODE_sg_start 228 3
shrincs_block b7 := symRun {} c7 5008#64 4
def c8 := window CODE_sg_start 231 2
shrincs_block b8 := symRun {} c8 5020#64 3
def c9 := window CODE_sg_start 233 7
shrincs_block b9 := symRun {} c9 5028#64 8
def c10 := window CODE_sg_start 277 3
shrincs_block b10 := symRun {} c10 5204#64 4
def c11 := window CODE_sg_start 212 1
shrincs_block b11 := symRun {} c11 4944#64 2
end Alias29.Images.Caller
