import Alias29Reloc
import Alias29Sections
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
def pc (base : Word) (n : Nat) := base + BitVec.ofNat 64 (4*n)
def post (base : Word) (i : Nat) (r : Result) (s : MachineState) :=
 r.st.toState s (r.pc.eval s + (pc base i - 4096#64))
variable {im : Image} {base : Word}
def readHalf (s : MachineState) (off : Word) :=
 (s.setReg .x7 ((s.getHalfword (s.getReg .x7 + off)).zeroExtend 64)).setPC (s.pc+4)
def c0 := window CODE_decode_hmsg_fields 0 51
shrincs_block b0 := symRun { noAlias := true } c0 4096#64 52
def c1 := window CODE_decode_hmsg_fields 52 15
shrincs_block b1 := symRun { noAlias := true } c1 4096#64 16
def c2 := window CODE_decode_hmsg_fields 68 16
shrincs_block b2 := symRun { noAlias := true } c2 4096#64 17
def c3 := window CODE_decode_hmsg_fields 85 38
shrincs_block b3 := symRun { noAlias := true } c3 4096#64 39
def c4 := window CODE_decode_hmsg_fields 124 19
shrincs_block b4 := symRun { noAlias := true } c4 4096#64 20
def c5 := window CODE_decode_hmsg_fields 144 19
shrincs_block b5 := symRun { noAlias := true } c5 4096#64 20
def c6 := window CODE_decode_hmsg_fields 164 19
shrincs_block b6 := symRun { noAlias := true } c6 4096#64 20
def c7 := window CODE_decode_hmsg_fields 184 19
shrincs_block b7 := symRun { noAlias := true } c7 4096#64 20
def c8 := window CODE_decode_hmsg_fields 204 15
shrincs_block b8 := symRun { noAlias := true } c8 4096#64 16
def c9 := window CODE_decode_hmsg_fields 220 18
shrincs_block b9 := symRun { noAlias := true } c9 4096#64 19
def c10 := window CODE_decode_hmsg_fields 239 15
shrincs_block b10 := symRun { noAlias := true } c10 4096#64 16
def c11 := window CODE_decode_hmsg_fields 255 15
shrincs_block b11 := symRun { noAlias := true } c11 4096#64 16
def c12 := window CODE_decode_hmsg_fields 271 11
shrincs_block b12 := symRun { noAlias := true } c12 4096#64 12
end Alias29.Images.Fields
