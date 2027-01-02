import Alias29StartBlocks
import Alias29ColumnAudit
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

def c_launch := window CODE_kg_start 0 8
theorem at_launch : CodeAt Keygen.image 4096#64 c_launch :=
  CodeAt_sub keygen_CODE_kg_start_at 0 8 (by decide)
abbrev b_launch.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (zC 0x1020), r10 := (zC 3), r11 := (zC 0), r12 := (zC 0x50000), r13 := (zC 0xffffffffffffffff), r14 := (zC 0xffffffffffffffff), r15 := (zR .x2), r16 := (zA (zR .x2) (zC 128)) }, [], []⟩, (zC 0x209c), .jump, 8, 8⟩
theorem b_launch : (symRun { noAlias := true } c_launch 4096#64 9) = some b_launch.res := by rfl
def launch (s : MachineState) := b_launch.res.toState s
theorem run_launch (s : MachineState) (hp : s.pc = 4096#64) (ho : b_launch.res.obligs s) :
    Steps Keygen.image s b_launch.res.steps b_launch.res.cycles (launch s) :=
  symRun_sound b_launch at_launch s hp ho

def c_setup := window CODE_ht_tree 0 23
theorem at_setup : CodeAt Keygen.image 8348#64 c_setup :=
  CodeAt_sub keygen_CODE_ht_tree_at 0 23 (by decide)
abbrev b_setup.res : Result :=
  ⟨⟨{ RegFile.init with r2 := (zA (zR .x2) (zC 0xffffffffffffff90)), r5 := (zC 0), r6 := (zC 12), r8 := (zR .x10), r9 := (zR .x11), r18 := (zR .x12), r19 := (zR .x13), r20 := (zR .x14), r21 := (zR .x15), r22 := (zC 0) }, [((zM .x2 0xfffffffffffffff0), (zR .x16)), ((zM .x2 0xffffffffffffffe0), (zR .x25)), ((zM .x2 0xffffffffffffffd8), (zR .x24)), ((zM .x2 0xffffffffffffffd0), (zR .x23)), ((zM .x2 0xffffffffffffffc8), (zR .x22)), ((zM .x2 0xffffffffffffffc0), (zR .x21)), ((zM .x2 0xffffffffffffffb8), (zR .x20)), ((zM .x2 0xffffffffffffffb0), (zR .x19)), ((zM .x2 0xffffffffffffffa8), (zR .x18)), ((zM .x2 0xffffffffffffffa0), (zR .x9)), ((zM .x2 0xffffffffffffff98), (zR .x8)), ((zM .x2 0xffffffffffffff90), (zR .x1))], [zV .x2 0xfffffffffffffff0, zV .x2 0xffffffffffffffe0, zV .x2 0xffffffffffffffd8, zV .x2 0xffffffffffffffd0, zV .x2 0xffffffffffffffc8, zV .x2 0xffffffffffffffc0, zV .x2 0xffffffffffffffb8, zV .x2 0xffffffffffffffb0, zV .x2 0xffffffffffffffa8, zV .x2 0xffffffffffffffa0, zV .x2 0xffffffffffffff98, zV .x2 0xffffffffffffff90]⟩, (zC 0x20f8), .branch, 23, 26⟩
theorem b_setup : (symRun { noAlias := true } c_setup 8348#64 24) = some b_setup.res := by rfl
def setup (s : MachineState) := b_setup.res.toState s
theorem run_setup (s : MachineState) (hp : s.pc = 8348#64) (ho : b_setup.res.obligs s) :
    Steps Keygen.image s b_setup.res.steps b_setup.res.cycles (setup s) :=
  symRun_sound b_setup at_setup s hp ho

def c_group := window CODE_ht_tree 23 4
theorem at_group : CodeAt Keygen.image 8440#64 c_group :=
  CodeAt_sub keygen_CODE_ht_tree_at 23 4 (by decide)
abbrev b_group.res : Result :=
  let e0 := (.bin .divu (zR .x19) (zR .x6))
  let e1 := (.bin .divu (zR .x22) (zR .x6))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := e1, r23 := (zC 0x6000) }, [], []⟩, (.ite .eq e1 e0 (zC 0x2120) (zC 0x2108)), .branch, 4, 10⟩
theorem b_group : (symRun { noAlias := true } c_group 8440#64 5) = some b_group.res := by rfl
def group (s : MachineState) := b_group.res.toState s
theorem run_group (s : MachineState) (hp : s.pc = 8440#64) (ho : b_group.res.obligs s) :
    Steps Keygen.image s b_group.res.steps b_group.res.cycles (group s) :=
  symRun_sound b_group at_group s hp ho

def c_load := window CODE_ht_tree 27 6
theorem at_load : CodeAt Keygen.image 8456#64 c_load :=
  CodeAt_sub keygen_CODE_ht_tree_at 27 6 (by decide)
abbrev b_load.res : Result :=
  let e0 := (zA (zR .x23) (zC 0xfffffffffffffc00))
  ⟨⟨{ RegFile.init with r1 := (zC 0x2120), r10 := (zR .x8), r11 := (zR .x9), r13 := (.ld (zA (zR .x21) (zC 8))), r14 := e0, r23 := e0 }, [], [zV .x21 8]⟩, (zC 0x1d38), .jump, 6, 6⟩
theorem b_load : (symRun { noAlias := true } c_load 8456#64 7) = some b_load.res := by rfl
def load (s : MachineState) := b_load.res.toState s
theorem run_load (s : MachineState) (hp : s.pc = 8456#64) (ho : b_load.res.obligs s) :
    Steps Keygen.image s b_load.res.steps b_load.res.cycles (load s) :=
  symRun_sound b_load at_load s hp ho

def c_save := window CODE_coefs 0 13
theorem at_save : CodeAt Keygen.image 7480#64 c_save :=
  CodeAt_sub keygen_CODE_coefs_at 0 13 (by decide)
abbrev b_save.res : Result :=
  let e0 := (zU (zR .x12) (zC 12))
  let e1 := (zS (zR .x13) e0)
  ⟨⟨{ RegFile.init with r2 := (zA (zR .x2) (zC 0xffffffffffffffb0)), r5 := (zC 12), r6 := e0, r13 := e1 }, [((zM .x2 0xfffffffffffffff0), (zR .x23)), ((zM .x2 0xffffffffffffffe8), (zR .x22)), ((zM .x2 0xffffffffffffffe0), (zR .x21)), ((zM .x2 0xffffffffffffffd8), (zR .x20)), ((zM .x2 0xffffffffffffffd0), (zR .x19)), ((zM .x2 0xffffffffffffffc8), (zR .x18)), ((zM .x2 0xffffffffffffffc0), (zR .x9)), ((zM .x2 0xffffffffffffffb0), (zR .x1))], [zV .x2 0xfffffffffffffff0, zV .x2 0xffffffffffffffe8, zV .x2 0xffffffffffffffe0, zV .x2 0xffffffffffffffd8, zV .x2 0xffffffffffffffd0, zV .x2 0xffffffffffffffc8, zV .x2 0xffffffffffffffc0, zV .x2 0xffffffffffffffb0]⟩, (.ite .ltu e1 (zC 12) (zC 0x1d70) (zC 0x1d6c)), .branch, 13, 16⟩
theorem b_save : (symRun { noAlias := true } c_save 7480#64 14) = some b_save.res := by rfl
def save (s : MachineState) := b_save.res.toState s
theorem run_save (s : MachineState) (hp : s.pc = 7480#64) (ho : b_save.res.obligs s) :
    Steps Keygen.image s b_save.res.steps b_save.res.cycles (save s) :=
  symRun_sound b_save at_save s hp ho

def c_seed := window CODE_coefs 13 28
theorem at_seed : CodeAt Keygen.image 7532#64 c_seed :=
  CodeAt_sub keygen_CODE_coefs_at 13 28 (by decide)
abbrev b_seed.res : Result :=
  let e0 := (zL (zR .x10) (zC 12))
  let e1 := (zL (zR .x12) (zC 16))
  let e2 := (zO e0 e1)
  let e3 := (zO e2 (zC 1))
  let e4 := (zL (zR .x5) (zC 6))
  let e5 := (zA (zR .x14) e4)
  ⟨⟨{ RegFile.init with r5 := (zC 0), r6 := e3, r7 := (zC 0x10000000), r10 := (zC 0x1000), r11 := (zC 64), r12 := (zC 0x4000), r13 := (zR .x5), r16 := (zC 0x1000), r18 := (zC 0x4000), r19 := (zR .x14), r20 := (zA e5 (zC 32)) }, [((zZ 0x1000), e3), ((zZ 0x1038), (zC 0)), ((zZ 0x1030), (zC 0)), ((zZ 0x1028), (zC 0)), ((zZ 0x1020), (zC 0)), ((zZ 0x1018), (.ld (zC 24))), ((zZ 0x1010), (.ld (zC 16))), ((zZ 0x1008), (zR .x11)), ((zM .x14 0x320), e5)], [.ne (zZ 24) (zM .x14 0x320), .ne (zZ 16) (zM .x14 0x320), zV .x14 0x320]⟩, (zC 0x1dd8), .ecall, 27, 27⟩
theorem b_seed : (symRun { noAlias := true } c_seed 7532#64 29) = some b_seed.res := by rfl
def seed (s : MachineState) := b_seed.res.toState s
theorem run_seed (s : MachineState) (hp : s.pc = 7532#64) (ho : b_seed.res.obligs s) :
    Steps Keygen.image s b_seed.res.steps b_seed.res.cycles (seed s) :=
  symRun_sound b_seed at_seed s hp ho
theorem fetch_seed (s : MachineState) (ho : b_seed.res.obligs s) :
    fetch Keygen.image (seed s) = some (.base .ECALL) :=
  symRun_ecall b_seed at_seed s ho rfl

def c_back := window CODE_coefs 41 5
theorem at_back : CodeAt Keygen.image 7644#64 c_back :=
  CodeAt_sub keygen_CODE_coefs_at 41 5 (by decide)
abbrev b_back.res : Result :=
  let e0 := (zA (zR .x13) (zC 0xffffffffffffffff))
  ⟨⟨{ RegFile.init with r6 := (zA (zR .x6) (zR .x7)), r9 := (zA (zR .x12) (zC 24)), r12 := (zA (zR .x12) (zC 32)), r13 := e0 }, [], []⟩, (.ite .ge e0 (zC 0) (zC 0x1dd4) (zC 0x1df0)), .branch, 5, 5⟩
theorem b_back : (symRun { noAlias := true } c_back 7644#64 6) = some b_back.res := by rfl
def back (s : MachineState) := b_back.res.toState s
theorem run_back (s : MachineState) (hp : s.pc = 7644#64) (ho : b_back.res.obligs s) :
    Steps Keygen.image s b_back.res.steps b_back.res.cycles (back s) :=
  symRun_sound b_back at_back s hp ho

def c_slot := window CODE_coefs 39 2
theorem at_slot : CodeAt Keygen.image 7636#64 c_slot :=
  CodeAt_sub keygen_CODE_coefs_at 39 2 (by decide)
abbrev b_slot.res : Result :=
  ⟨⟨RegFile.init, [((zM .x16 0), (zR .x6))], [zV .x16 0]⟩, (zC 0x1dd8), .ecall, 1, 1⟩
theorem b_slot : (symRun { noAlias := true } c_slot 7636#64 3) = some b_slot.res := by rfl
def slot (s : MachineState) := b_slot.res.toState s
theorem run_slot (s : MachineState) (hp : s.pc = 7636#64) (ho : b_slot.res.obligs s) :
    Steps Keygen.image s b_slot.res.steps b_slot.res.cycles (slot s) :=
  symRun_sound b_slot at_slot s hp ho
theorem fetch_slot (s : MachineState) (ho : b_slot.res.obligs s) :
    fetch Keygen.image (slot s) = some (.base .ECALL) :=
  symRun_ecall b_slot at_slot s ho rfl
end Alias29.Images.KeyFloor
