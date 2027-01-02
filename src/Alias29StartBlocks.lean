import Alias29AttemptLink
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
abbrev b0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1028#64), r10 := (.c 3#64), r11 := (.c 0#64), r12 := (.c 0x50000#64), r13 := (.c 0xffffffffffffffff#64), r14 := (.c 0xffffffffffffffff#64), r15 := (.c 0xfffbf0#64), r16 := (.c 0xffef70#64) }, [], []⟩, (.c 0x2484#64), .jump, 10, 10⟩
theorem b0 : (symRun { noAlias := true } c0 4096#64 11) = some b0.res := by rfl
def st0 (s : MachineState) := b0.res.toState s
theorem run0 (s : MachineState) (hp : s.pc = 4096#64) (ho : b0.res.obligs s) :
    Steps Sign.image s 10 10 (st0 s) := symRun_sound b0 at0 s hp ho
def c10 := window CODE_sg_start 10 1
theorem at10 : CodeAt Sign.image 4136#64 c10 :=
  CodeAt_sub sign_CODE_sg_start_at 10 1 (by decide)
abbrev b10.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x10) (.c 0#64) (.c 0x1454#64) (.c 0x102c#64)), .branch, 1, 1⟩
theorem b10 : (symRun { noAlias := true } c10 4136#64 2) = some b10.res := by rfl
def st10 (s : MachineState) := b10.res.toState s
theorem run10 (s : MachineState) (hp : s.pc = 4136#64) (ho : b10.res.obligs s) :
    Steps Sign.image s 1 1 (st10 s) := symRun_sound b10 at10 s hp ho
def c11 := window CODE_sg_start 11 14
theorem at11 : CodeAt Sign.image 4140#64 c11 :=
  CodeAt_sub sign_CODE_sg_start_at 11 14 (by decide)
abbrev b11.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x50048#64))
  let e1 : E := (.bin .sll e0 (.c 45#64))
  let e2 : E := (.ld (.c 0xfffca0#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x1064#64), r5 := e1, r8 := (.c 0x50000#64), r9 := (.c 0xfffc70#64), r10 := (.bin .or (.bin .srl (.ld (.c 0x50040#64)) (.c 19#64)) e1), r11 := (.bin .srl e0 (.c 19#64)), r12 := e2, r18 := e2, r19 := (.c 0x1380#64) }, [], []⟩, (.c 0x43cc#64), .jump, 14, 14⟩
theorem b11 : (symRun { noAlias := true } c11 4140#64 15) = some b11.res := by rfl
def st11 (s : MachineState) := b11.res.toState s
theorem run11 (s : MachineState) (hp : s.pc = 4140#64) (ho : b11.res.obligs s) :
    Steps Sign.image s 14 14 (st11 s) := symRun_sound b11 at11 s hp ho
def c25 := window CODE_sg_start 25 11
theorem at25 : CodeAt Sign.image 4196#64 c25 :=
  CodeAt_sub sign_CODE_sg_start_at 25 11 (by decide)
abbrev b25.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 104#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 45#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x1090#64), r5 := e2, r10 := (.bin .or (.bin .srl (.ld (.bin .add (.reg .x8) (.c 96#64))) (.c 19#64)) e2), r11 := (.bin .srl e1 (.c 19#64)), r12 := (.reg .x18) }, [(⟨(some (.reg .x19)), 24#64⟩, (.reg .x11)), (⟨(some (.reg .x19)), 16#64⟩, (.reg .x10)), (⟨(some (.reg .x19)), 0#64⟩, (.reg .x12))], [.ne ⟨(some (.reg .x8)), 104#64⟩ ⟨(some (.reg .x19)), 0#64⟩, .ne ⟨(some (.reg .x8)), 104#64⟩ ⟨(some (.reg .x19)), 16#64⟩, .ne ⟨(some (.reg .x8)), 104#64⟩ ⟨(some (.reg .x19)), 24#64⟩, .valid ⟨(some (.reg .x8)), 104#64⟩ 8, .ne ⟨(some (.reg .x8)), 96#64⟩ ⟨(some (.reg .x19)), 0#64⟩, .ne ⟨(some (.reg .x8)), 96#64⟩ ⟨(some (.reg .x19)), 16#64⟩, .ne ⟨(some (.reg .x8)), 96#64⟩ ⟨(some (.reg .x19)), 24#64⟩, .valid ⟨(some (.reg .x8)), 96#64⟩ 8, .valid ⟨(some (.reg .x19)), 24#64⟩ 8, .valid ⟨(some (.reg .x19)), 16#64⟩ 8, .valid ⟨(some (.reg .x19)), 0#64⟩ 8]⟩, (.c 0x43cc#64), .jump, 11, 11⟩
theorem b25 : (symRun { noAlias := true } c25 4196#64 12) = some b25.res := by rfl
def st25 (s : MachineState) := b25.res.toState s
theorem run25 (s : MachineState) (hp : s.pc = 4196#64) (ho : b25.res.obligs s) :
    Steps Sign.image s 11 11 (st25 s) := symRun_sound b25 at25 s hp ho
def c36 := window CODE_sg_start 36 8
theorem at36 : CodeAt Sign.image 4240#64 c36 :=
  CodeAt_sub sign_CODE_sg_start_at 36 8 (by decide)
abbrev b36.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x10b0#64), r10 := (.c 0x10000#64), r11 := (.c 11#64), r12 := (.c 43#64), r13 := (.c 0x18c#64) }, [(⟨(some (.reg .x19)), 40#64⟩, (.reg .x11)), (⟨(some (.reg .x19)), 32#64⟩, (.reg .x10)), (⟨(some (.reg .x19)), 8#64⟩, (.reg .x12))], [.valid ⟨(some (.reg .x19)), 40#64⟩ 8, .valid ⟨(some (.reg .x19)), 32#64⟩ 8, .valid ⟨(some (.reg .x19)), 8#64⟩ 8]⟩, (.c 0x2c70#64), .jump, 8, 8⟩
theorem b36 : (symRun { noAlias := true } c36 4240#64 9) = some b36.res := by rfl
def st36 (s : MachineState) := b36.res.toState s
theorem run36 (s : MachineState) (hp : s.pc = 4240#64) (ho : b36.res.obligs s) :
    Steps Sign.image s 8 8 (st36 s) := symRun_sound b36 at36 s hp ho
def c44 := window CODE_sg_start 44 5
theorem at44 : CodeAt Sign.image 4272#64 c44 :=
  CodeAt_sub sign_CODE_sg_start_at 44 5 (by decide)
abbrev b44.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x10c4#64), r10 := (.c 0x28000#64), r11 := (.c 11#64), r12 := (.c 54#64), r13 := (.c 0x1b3#64) }, [], []⟩, (.c 0x2c70#64), .jump, 5, 5⟩
theorem b44 : (symRun { noAlias := true } c44 4272#64 6) = some b44.res := by rfl
def st44 (s : MachineState) := b44.res.toState s
theorem run44 (s : MachineState) (hp : s.pc = 4272#64) (ho : b44.res.obligs s) :
    Steps Sign.image s 5 5 (st44 s) := symRun_sound b44 at44 s hp ho
def c49 := window CODE_sg_start 49 21
theorem at49 : CodeAt Sign.image 4292#64 c49 :=
  CodeAt_sub sign_CODE_sg_start_at 49 21 (by decide)
abbrev b49.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 72#64))
  let e1 : E := (.ld (.c 8#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e0, r7 := e1, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, e0), (⟨none, 0x1028#64⟩, (.ld (.c 64#64))), (⟨none, 0x1020#64⟩, (.ld (.c 56#64))), (⟨none, 0x1018#64⟩, (.ld (.c 48#64))), (⟨none, 0x1010#64⟩, e1), (⟨none, 0x1008#64⟩, (.ld (.c 0#64))), (⟨none, 0x1000#64⟩, (.c 2#64))], []⟩, (.c 0x1114#64), .ecall, 20, 20⟩
theorem b49 : (symRun { noAlias := true } c49 4292#64 22) = some b49.res := by rfl
def st49 (s : MachineState) := b49.res.toState s
theorem run49 (s : MachineState) (hp : s.pc = 4292#64) (ho : b49.res.obligs s) :
    Steps Sign.image s 20 20 (st49 s) := symRun_sound b49 at49 s hp ho
theorem call49 (s : MachineState) :
    fetch Sign.image (st49 s) = some (.base .ECALL) := symRun_ecall b49 at49 s True.intro rfl
def c70 := window CODE_sg_start 70 11
theorem at70 : CodeAt Sign.image 4376#64 c70 :=
  CodeAt_sub sign_CODE_sg_start_at 70 11 (by decide)
abbrev b70.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.ld (.reg .x12)), r9 := (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 36#64)) (.c 36#64)), r18 := (.c 0#64), r19 := (.c 0x4000000#64), r20 := (.c 0#64), r21 := (.c 0x1380#64), r22 := (.ld (.c 0x1380#64)), r23 := (.ld (.c 0x1388#64)) }, [], [.valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x1144#64), .endOfCode, 11, 11⟩
theorem b70 : (symRun { noAlias := true } c70 4376#64 12) = some b70.res := by rfl
def st70 (s : MachineState) := b70.res.toState s
theorem run70 (s : MachineState) (hp : s.pc = 4376#64) (ho : b70.res.obligs s) :
    Steps Sign.image s 11 11 (st70 s) := symRun_sound b70 at70 s hp ho
#print axioms run25
#print axioms run49
end Alias29.Images.Startup
