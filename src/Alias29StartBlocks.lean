import Alias29SymIrAbbrev
import Alias29AttemptLink
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

def c0 := window CODE_sg_start 0 10
theorem at0 : CodeAt Sign.image 4096#64 c0 :=
  CodeAt_sub sign_CODE_sg_start_at 0 10 (by decide)
abbrev b0.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x1028), r10 := (eC 3), r11 := (eC 0), r12 := (eC 0x50000), r13 := (eC 0xffffffffffffffff), r14 := (eC 0xffffffffffffffff), r15 := (eC 0xfffbf0), r16 := (eC 0xffef70) }, [], []⟩, (eC 0x2484), .jump, 10, 10⟩
theorem b0 : (symRun { noAlias := true } c0 4096#64 11) = some b0.res := by rfl
def st0 (s : MachineState) := b0.res.toState s
theorem run0 (s : MachineState) (hp : s.pc = 4096#64) (ho : b0.res.obligs s) :
    Steps Sign.image s 10 10 (st0 s) := symRun_sound b0 at0 s hp ho
def c10 := window CODE_sg_start 10 1
theorem at10 : CodeAt Sign.image 4136#64 c10 :=
  CodeAt_sub sign_CODE_sg_start_at 10 1 (by decide)
abbrev b10.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (eR .x10) (eC 0) (eC 0x1454) (eC 0x102c)), .branch, 1, 1⟩
theorem b10 : (symRun { noAlias := true } c10 4136#64 2) = some b10.res := by rfl
def st10 (s : MachineState) := b10.res.toState s
theorem run10 (s : MachineState) (hp : s.pc = 4136#64) (ho : b10.res.obligs s) :
    Steps Sign.image s 1 1 (st10 s) := symRun_sound b10 at10 s hp ho
def c11 := window CODE_sg_start 11 14
theorem at11 : CodeAt Sign.image 4140#64 c11 :=
  CodeAt_sub sign_CODE_sg_start_at 11 14 (by decide)
abbrev b11.res : Result :=
  let e0 := (.ld (eC 0x50048))
  let e1 := (bL e0 (eC 45))
  let e2 := (.ld (eC 0xfffca0))
  ⟨⟨{ RegFile.init with r1 := (eC 0x1064), r5 := e1, r8 := (eC 0x50000), r9 := (eC 0xfffc70), r10 := (bO (bR (.ld (eC 0x50040)) (eC 19)) e1), r11 := (bR e0 (eC 19)), r12 := e2, r18 := e2, r19 := (eC 0x1380) }, [], []⟩, (eC 0x43cc), .jump, 14, 14⟩
theorem b11 : (symRun { noAlias := true } c11 4140#64 15) = some b11.res := by rfl
def st11 (s : MachineState) := b11.res.toState s
theorem run11 (s : MachineState) (hp : s.pc = 4140#64) (ho : b11.res.obligs s) :
    Steps Sign.image s 14 14 (st11 s) := symRun_sound b11 at11 s hp ho
def c25 := window CODE_sg_start 25 11
theorem at25 : CodeAt Sign.image 4196#64 c25 :=
  CodeAt_sub sign_CODE_sg_start_at 25 11 (by decide)
abbrev b25.res : Result :=
  let e0 := (bA (eR .x8) (eC 104))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 45))
  ⟨⟨{ RegFile.init with r1 := (eC 0x1090), r5 := e2, r10 := (bO (bR (.ld (bA (eR .x8) (eC 96))) (eC 19)) e2), r11 := (bR e1 (eC 19)), r12 := (eR .x18) }, [((mA .x19 24), (eR .x11)), ((mA .x19 16), (eR .x10)), ((mA .x19 0), (eR .x12))], [.ne (mA .x8 104) (mA .x19 0), .ne (mA .x8 104) (mA .x19 16), .ne (mA .x8 104) (mA .x19 24), .valid (mA .x8 104) 8, .ne (mA .x8 96) (mA .x19 0), .ne (mA .x8 96) (mA .x19 16), .ne (mA .x8 96) (mA .x19 24), .valid (mA .x8 96) 8, .valid (mA .x19 24) 8, .valid (mA .x19 16) 8, .valid (mA .x19 0) 8]⟩, (eC 0x43cc), .jump, 11, 11⟩
theorem b25 : (symRun { noAlias := true } c25 4196#64 12) = some b25.res := by rfl
def st25 (s : MachineState) := b25.res.toState s
theorem run25 (s : MachineState) (hp : s.pc = 4196#64) (ho : b25.res.obligs s) :
    Steps Sign.image s 11 11 (st25 s) := symRun_sound b25 at25 s hp ho
def c36 := window CODE_sg_start 36 8
theorem at36 : CodeAt Sign.image 4240#64 c36 :=
  CodeAt_sub sign_CODE_sg_start_at 36 8 (by decide)
abbrev b36.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x10b0), r10 := (eC 0x10000), r11 := (eC 11), r12 := (eC 43), r13 := (eC 0x18c) }, [((mA .x19 40), (eR .x11)), ((mA .x19 32), (eR .x10)), ((mA .x19 8), (eR .x12))], [.valid (mA .x19 40) 8, .valid (mA .x19 32) 8, .valid (mA .x19 8) 8]⟩, (eC 0x2c70), .jump, 8, 8⟩
theorem b36 : (symRun { noAlias := true } c36 4240#64 9) = some b36.res := by rfl
def st36 (s : MachineState) := b36.res.toState s
theorem run36 (s : MachineState) (hp : s.pc = 4240#64) (ho : b36.res.obligs s) :
    Steps Sign.image s 8 8 (st36 s) := symRun_sound b36 at36 s hp ho
def c44 := window CODE_sg_start 44 5
theorem at44 : CodeAt Sign.image 4272#64 c44 :=
  CodeAt_sub sign_CODE_sg_start_at 44 5 (by decide)
abbrev b44.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x10c4), r10 := (eC 0x28000), r11 := (eC 11), r12 := (eC 54), r13 := (eC 0x1b3) }, [], []⟩, (eC 0x2c70), .jump, 5, 5⟩
theorem b44 : (symRun { noAlias := true } c44 4272#64 6) = some b44.res := by rfl
def st44 (s : MachineState) := b44.res.toState s
theorem run44 (s : MachineState) (hp : s.pc = 4272#64) (ho : b44.res.obligs s) :
    Steps Sign.image s 5 5 (st44 s) := symRun_sound b44 at44 s hp ho
def c49 := window CODE_sg_start 49 21
theorem at49 : CodeAt Sign.image 4292#64 c49 :=
  CodeAt_sub sign_CODE_sg_start_at 49 21 (by decide)
abbrev b49.res : Result :=
  let e0 := (.ld (eC 72))
  let e1 := (.ld (eC 8))
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := e0, r7 := e1, r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040) }, [((mN 0x1038), (eC 0)), ((mN 0x1030), e0), ((mN 0x1028), (.ld (eC 64))), ((mN 0x1020), (.ld (eC 56))), ((mN 0x1018), (.ld (eC 48))), ((mN 0x1010), e1), ((mN 0x1008), (.ld (eC 0))), ((mN 0x1000), (eC 2))], []⟩, (eC 0x1114), .ecall, 20, 20⟩
theorem b49 : (symRun { noAlias := true } c49 4292#64 22) = some b49.res := by rfl
def st49 (s : MachineState) := b49.res.toState s
theorem run49 (s : MachineState) (hp : s.pc = 4292#64) (ho : b49.res.obligs s) :
    Steps Sign.image s 20 20 (st49 s) := symRun_sound b49 at49 s hp ho
theorem call49 (s : MachineState) :
    fetch Sign.image (st49 s) = some (.base .ECALL) := symRun_ecall b49 at49 s True.intro rfl
def c70 := window CODE_sg_start 70 11
theorem at70 : CodeAt Sign.image 4376#64 c70 :=
  CodeAt_sub sign_CODE_sg_start_at 70 11 (by decide)
abbrev b70.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (.ld (eR .x12)), r9 := (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 36)) (eC 36)), r18 := (eC 0), r19 := (eC 0x4000000), r20 := (eC 0), r21 := (eC 0x1380), r22 := (.ld (eC 0x1380)), r23 := (.ld (eC 0x1388)) }, [], [.valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x1144), .endOfCode, 11, 11⟩
theorem b70 : (symRun { noAlias := true } c70 4376#64 12) = some b70.res := by rfl
def st70 (s : MachineState) := b70.res.toState s
theorem run70 (s : MachineState) (hp : s.pc = 4376#64) (ho : b70.res.obligs s) :
    Steps Sign.image s 11 11 (st70 s) := symRun_sound b70 at70 s hp ho
#print axioms run25
#print axioms run49
end Alias29.Images.Startup
