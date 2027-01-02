import Alias29SymIrAbbrev
import Alias29FieldPhysical
namespace Alias29.Images.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

def c0 := window CODE_vf_start 25 1
theorem at0 : CodeAt Verify.image 4196#64 c0 :=
  CodeAt_sub verify_CODE_vf_start_at 25 1 (by decide)
abbrev b0.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x1068) }, [], []⟩, (eC 0x13c0), .jump, 1, 1⟩
theorem b0 : (symRun {} c0 4196#64 2) = some b0.res := by rfl
def st0 (s : MachineState) := b0.res.toState s
theorem run0 (s : MachineState) (hp : s.pc = 4196#64) (ho : b0.res.obligs s) :
    Steps Verify.image s 1 1 (st0 s) := symRun_sound b0 at0 s hp ho
def c1 := window CODE_vf_start 26 1
theorem at1 : CodeAt Verify.image 4200#64 c1 :=
  CodeAt_sub verify_CODE_vf_start_at 26 1 (by decide)
abbrev b1.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (eR .x10) (eC 0) (eC 0x1184) (eC 0x106c)), .branch, 1, 1⟩
theorem b1 : (symRun {} c1 4200#64 2) = some b1.res := by rfl
def st1 (s : MachineState) := b1.res.toState s
theorem run1 (s : MachineState) (hp : s.pc = 4200#64) (ho : b1.res.obligs s) :
    Steps Verify.image s 1 1 (st1 s) := symRun_sound b1 at1 s hp ho
def c2 := window CODE_vf_start 27 2
theorem at2 : CodeAt Verify.image 4204#64 c2 :=
  CodeAt_sub verify_CODE_vf_start_at 27 2 (by decide)
abbrev b2.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x1074), r8 := (eR .x11) }, [], []⟩, (eC 0x1538), .jump, 2, 2⟩
theorem b2 : (symRun {} c2 4204#64 3) = some b2.res := by rfl
def st2 (s : MachineState) := b2.res.toState s
theorem run2 (s : MachineState) (hp : s.pc = 4204#64) (ho : b2.res.obligs s) :
    Steps Verify.image s 2 2 (st2 s) := symRun_sound b2 at2 s hp ho
def c3 := window CODE_vf_start 97 3
theorem at3 : CodeAt Verify.image 4484#64 c3 :=
  CodeAt_sub verify_CODE_vf_start_at 97 3 (by decide)
abbrev b3.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x118c), .ecall, 2, 2⟩
theorem b3 : (symRun {} c3 4484#64 4) = some b3.res := by rfl
def st3 (s : MachineState) := b3.res.toState s
theorem run3 (s : MachineState) (hp : s.pc = 4484#64) (ho : b3.res.obligs s) :
    Steps Verify.image s 2 2 (st3 s) := symRun_sound b3 at3 s hp ho
theorem call3 (s : MachineState) :
    fetch Verify.image (st3 s) = some (.base .ECALL) := symRun_ecall b3 at3 s True.intro rfl
def c4 := window CODE_sg_start 213 1
theorem at4 : CodeAt Sign.image 4948#64 c4 :=
  CodeAt_sub sign_CODE_sg_start_at 213 1 (by decide)
abbrev b4.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x1358) }, [], []⟩, (eC 0x268c), .jump, 1, 1⟩
theorem b4 : (symRun {} c4 4948#64 2) = some b4.res := by rfl
def st4 (s : MachineState) := b4.res.toState s
theorem run4 (s : MachineState) (hp : s.pc = 4948#64) (ho : b4.res.obligs s) :
    Steps Sign.image s 1 1 (st4 s) := symRun_sound b4 at4 s hp ho
def c5 := window CODE_sg_start 214 1
theorem at5 : CodeAt Sign.image 4952#64 c5 :=
  CodeAt_sub sign_CODE_sg_start_at 214 1 (by decide)
abbrev b5.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (eR .x10) (eC 0) (eC 0x1454) (eC 0x135c)), .branch, 1, 1⟩
theorem b5 : (symRun {} c5 4952#64 2) = some b5.res := by rfl
def st5 (s : MachineState) := b5.res.toState s
theorem run5 (s : MachineState) (hp : s.pc = 4952#64) (ho : b5.res.obligs s) :
    Steps Sign.image s 1 1 (st5 s) := symRun_sound b5 at5 s hp ho
def c6 := window CODE_sg_start 215 13
theorem at6 : CodeAt Sign.image 4956#64 c6 :=
  CodeAt_sub sign_CODE_sg_start_at 215 13 (by decide)
abbrev b6.res : Result :=
  let e0 := (bR (eR .x12) (eC 8))
  let e1 := (bA (eR .x8) (eR .x18))
  let e2 := (bU e1 (eR .x8))
  let e3 := (bA (eR .x9) e2)
  let e4 := (bL e3 (eC 36))
  let e5 := (bR e4 (eC 36))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := e1, r7 := e5, r24 := (eR .x12), r25 := (eR .x13) }, [((mN 0x1068), e5), ((mN 0x1060), e1)], []⟩, (.ite .ne e0 (eC 0) (eC 0x139c) (eC 0x1390)), .branch, 13, 13⟩
theorem b6 : (symRun {} c6 4956#64 14) = some b6.res := by rfl
def st6 (s : MachineState) := b6.res.toState s
theorem run6 (s : MachineState) (hp : s.pc = 4956#64) (ho : b6.res.obligs s) :
    Steps Sign.image s 13 13 (st6 s) := symRun_sound b6 at6 s hp ho
def c7 := window CODE_sg_start 228 3
theorem at7 : CodeAt Sign.image 5008#64 c7 :=
  CodeAt_sub sign_CODE_sg_start_at 228 3 (by decide)
abbrev b7.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (.ld (bA (eR .x21) (eC 32))), r7 := (.ld (bA (eR .x21) (eC 40))) }, [], [.valid (mA .x21 40) 8, .valid (mA .x21 32) 8]⟩, (eC 0x13a4), .jump, 3, 3⟩
theorem b7 : (symRun {} c7 5008#64 4) = some b7.res := by rfl
def st7 (s : MachineState) := b7.res.toState s
theorem run7 (s : MachineState) (hp : s.pc = 5008#64) (ho : b7.res.obligs s) :
    Steps Sign.image s 3 3 (st7 s) := symRun_sound b7 at7 s hp ho
def c8 := window CODE_sg_start 231 2
theorem at8 : CodeAt Sign.image 5020#64 c8 :=
  CodeAt_sub sign_CODE_sg_start_at 231 2 (by decide)
abbrev b8.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (.ld (bA (eR .x21) (eC 16))), r7 := (.ld (bA (eR .x21) (eC 24))) }, [], [.valid (mA .x21 24) 8, .valid (mA .x21 16) 8]⟩, (eC 0x13a4), .endOfCode, 2, 2⟩
theorem b8 : (symRun {} c8 5020#64 3) = some b8.res := by rfl
def st8 (s : MachineState) := b8.res.toState s
theorem run8 (s : MachineState) (hp : s.pc = 5020#64) (ho : b8.res.obligs s) :
    Steps Sign.image s 2 2 (st8 s) := symRun_sound b8 at8 s hp ho
def c9 := window CODE_sg_start 233 7
theorem at9 : CodeAt Sign.image 5028#64 c9 :=
  CodeAt_sub sign_CODE_sg_start_at 233 7 (by decide)
abbrev b9.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x13c0), r5 := (eC 0x1090), r12 := (eR .x24), r13 := (eR .x25) }, [((mN 0x1098), (eR .x7)), ((mN 0x1090), (eR .x6))], []⟩, (eC 0x2804), .jump, 7, 7⟩
theorem b9 : (symRun {} c9 5028#64 8) = some b9.res := by rfl
def st9 (s : MachineState) := b9.res.toState s
theorem run9 (s : MachineState) (hp : s.pc = 5028#64) (ho : b9.res.obligs s) :
    Steps Sign.image s 7 7 (st9 s) := symRun_sound b9 at9 s hp ho
def c10 := window CODE_sg_start 277 3
theorem at10 : CodeAt Sign.image 5204#64 c10 :=
  CodeAt_sub sign_CODE_sg_start_at 277 3 (by decide)
abbrev b10.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x145c), .ecall, 2, 2⟩
theorem b10 : (symRun {} c10 5204#64 4) = some b10.res := by rfl
def st10 (s : MachineState) := b10.res.toState s
theorem run10 (s : MachineState) (hp : s.pc = 5204#64) (ho : b10.res.obligs s) :
    Steps Sign.image s 2 2 (st10 s) := symRun_sound b10 at10 s hp ho
theorem call10 (s : MachineState) :
    fetch Sign.image (st10 s) = some (.base .ECALL) := symRun_ecall b10 at10 s True.intro rfl
def c11 := window CODE_sg_start 212 1
theorem at11 : CodeAt Sign.image 4944#64 c11 :=
  CodeAt_sub sign_CODE_sg_start_at 212 1 (by decide)
abbrev b11.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (eC 0x1454), .jump, 1, 1⟩
theorem b11 : (symRun {} c11 4944#64 2) = some b11.res := by rfl
def st11 (s : MachineState) := b11.res.toState s
theorem run11 (s : MachineState) (hp : s.pc = 4944#64) (ho : b11.res.obligs s) :
    Steps Sign.image s 1 1 (st11 s) := symRun_sound b11 at11 s hp ho
#print axioms run9
end Alias29.Images.Caller
