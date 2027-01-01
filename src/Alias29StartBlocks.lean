import Alias29AttemptLink

set_option debug.skipKernelTC false
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

def c0 := window CODE_sg_start 0 10
theorem at0 : CodeAt Sign.image 4096#64 c0 :=
  CodeAt_sub sign_CODE_sg_start_at 0 10 (by decide)
shrincs_block b0 := symRun { noAlias := true } c0 4096#64 11
def st0 (s : MachineState) := b0.res.toState s
theorem run0 (s : MachineState) (hp : s.pc = 4096#64) (ho : b0.res.obligs s) :
    Steps Sign.image s 10 10 (st0 s) := symRun_sound b0 at0 s hp ho
def c10 := window CODE_sg_start 10 1
theorem at10 : CodeAt Sign.image 4136#64 c10 :=
  CodeAt_sub sign_CODE_sg_start_at 10 1 (by decide)
shrincs_block b10 := symRun { noAlias := true } c10 4136#64 2
def st10 (s : MachineState) := b10.res.toState s
theorem run10 (s : MachineState) (hp : s.pc = 4136#64) (ho : b10.res.obligs s) :
    Steps Sign.image s 1 1 (st10 s) := symRun_sound b10 at10 s hp ho
def c11 := window CODE_sg_start 11 14
theorem at11 : CodeAt Sign.image 4140#64 c11 :=
  CodeAt_sub sign_CODE_sg_start_at 11 14 (by decide)
shrincs_block b11 := symRun { noAlias := true } c11 4140#64 15
def st11 (s : MachineState) := b11.res.toState s
theorem run11 (s : MachineState) (hp : s.pc = 4140#64) (ho : b11.res.obligs s) :
    Steps Sign.image s 14 14 (st11 s) := symRun_sound b11 at11 s hp ho
def c25 := window CODE_sg_start 25 11
theorem at25 : CodeAt Sign.image 4196#64 c25 :=
  CodeAt_sub sign_CODE_sg_start_at 25 11 (by decide)
shrincs_block b25 := symRun { noAlias := true } c25 4196#64 12
def st25 (s : MachineState) := b25.res.toState s
theorem run25 (s : MachineState) (hp : s.pc = 4196#64) (ho : b25.res.obligs s) :
    Steps Sign.image s 11 11 (st25 s) := symRun_sound b25 at25 s hp ho
def c36 := window CODE_sg_start 36 8
theorem at36 : CodeAt Sign.image 4240#64 c36 :=
  CodeAt_sub sign_CODE_sg_start_at 36 8 (by decide)
shrincs_block b36 := symRun { noAlias := true } c36 4240#64 9
def st36 (s : MachineState) := b36.res.toState s
theorem run36 (s : MachineState) (hp : s.pc = 4240#64) (ho : b36.res.obligs s) :
    Steps Sign.image s 8 8 (st36 s) := symRun_sound b36 at36 s hp ho
def c44 := window CODE_sg_start 44 5
theorem at44 : CodeAt Sign.image 4272#64 c44 :=
  CodeAt_sub sign_CODE_sg_start_at 44 5 (by decide)
shrincs_block b44 := symRun { noAlias := true } c44 4272#64 6
def st44 (s : MachineState) := b44.res.toState s
theorem run44 (s : MachineState) (hp : s.pc = 4272#64) (ho : b44.res.obligs s) :
    Steps Sign.image s 5 5 (st44 s) := symRun_sound b44 at44 s hp ho
def c49 := window CODE_sg_start 49 21
theorem at49 : CodeAt Sign.image 4292#64 c49 :=
  CodeAt_sub sign_CODE_sg_start_at 49 21 (by decide)
shrincs_block b49 := symRun { noAlias := true } c49 4292#64 22
def st49 (s : MachineState) := b49.res.toState s
theorem run49 (s : MachineState) (hp : s.pc = 4292#64) (ho : b49.res.obligs s) :
    Steps Sign.image s 20 20 (st49 s) := symRun_sound b49 at49 s hp ho
theorem call49 (s : MachineState) :
    fetch Sign.image (st49 s) = some (.base .ECALL) := symRun_ecall b49 at49 s True.intro rfl
def c70 := window CODE_sg_start 70 11
theorem at70 : CodeAt Sign.image 4376#64 c70 :=
  CodeAt_sub sign_CODE_sg_start_at 70 11 (by decide)
shrincs_block b70 := symRun { noAlias := true } c70 4376#64 12
def st70 (s : MachineState) := b70.res.toState s
theorem run70 (s : MachineState) (hp : s.pc = 4376#64) (ho : b70.res.obligs s) :
    Steps Sign.image s 11 11 (st70 s) := symRun_sound b70 at70 s hp ho
#print axioms run25
#print axioms run49
end Alias29.Images.Startup
