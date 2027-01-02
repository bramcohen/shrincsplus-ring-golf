import Alias29SymIrAbbrev
import Alias29StartBlocks
import Alias29ColumnAudit
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

def c_launch := window CODE_kg_start 0 8
theorem at_launch : CodeAt Keygen.image 4096#64 c_launch :=
  CodeAt_sub keygen_CODE_kg_start_at 0 8 (by decide)
abbrev b_launch.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eC 0x1020), r10 := (eC 3), r11 := (eC 0), r12 := (eC 0x50000), r13 := (eC 0xffffffffffffffff), r14 := (eC 0xffffffffffffffff), r15 := (eR .x2), r16 := (bA (eR .x2) (eC 128)) }, [], []⟩, (eC 0x209c), .jump, 8, 8⟩
theorem b_launch : (symRun { noAlias := true } c_launch 4096#64 9) = some b_launch.res := by rfl
def launch (s : MachineState) := b_launch.res.toState s
theorem run_launch (s : MachineState) (hp : s.pc = 4096#64) (ho : b_launch.res.obligs s) :
    Steps Keygen.image s b_launch.res.steps b_launch.res.cycles (launch s) :=
  symRun_sound b_launch at_launch s hp ho

def c_setup := window CODE_ht_tree 0 23
theorem at_setup : CodeAt Keygen.image 8348#64 c_setup :=
  CodeAt_sub keygen_CODE_ht_tree_at 0 23 (by decide)
abbrev b_setup.res : Result :=
  ⟨⟨{ RegFile.init with r2 := (bA (eR .x2) (eC 0xffffffffffffff90)), r5 := (eC 0), r6 := (eC 12), r8 := (eR .x10), r9 := (eR .x11), r18 := (eR .x12), r19 := (eR .x13), r20 := (eR .x14), r21 := (eR .x15), r22 := (eC 0) }, [((mA .x2 0xfffffffffffffff0), (eR .x16)), ((mA .x2 0xffffffffffffffe0), (eR .x25)), ((mA .x2 0xffffffffffffffd8), (eR .x24)), ((mA .x2 0xffffffffffffffd0), (eR .x23)), ((mA .x2 0xffffffffffffffc8), (eR .x22)), ((mA .x2 0xffffffffffffffc0), (eR .x21)), ((mA .x2 0xffffffffffffffb8), (eR .x20)), ((mA .x2 0xffffffffffffffb0), (eR .x19)), ((mA .x2 0xffffffffffffffa8), (eR .x18)), ((mA .x2 0xffffffffffffffa0), (eR .x9)), ((mA .x2 0xffffffffffffff98), (eR .x8)), ((mA .x2 0xffffffffffffff90), (eR .x1))], [.valid (mA .x2 0xfffffffffffffff0) 8, .valid (mA .x2 0xffffffffffffffe0) 8, .valid (mA .x2 0xffffffffffffffd8) 8, .valid (mA .x2 0xffffffffffffffd0) 8, .valid (mA .x2 0xffffffffffffffc8) 8, .valid (mA .x2 0xffffffffffffffc0) 8, .valid (mA .x2 0xffffffffffffffb8) 8, .valid (mA .x2 0xffffffffffffffb0) 8, .valid (mA .x2 0xffffffffffffffa8) 8, .valid (mA .x2 0xffffffffffffffa0) 8, .valid (mA .x2 0xffffffffffffff98) 8, .valid (mA .x2 0xffffffffffffff90) 8]⟩, (eC 0x20f8), .branch, 23, 26⟩
theorem b_setup : (symRun { noAlias := true } c_setup 8348#64 24) = some b_setup.res := by rfl
def setup (s : MachineState) := b_setup.res.toState s
theorem run_setup (s : MachineState) (hp : s.pc = 8348#64) (ho : b_setup.res.obligs s) :
    Steps Keygen.image s b_setup.res.steps b_setup.res.cycles (setup s) :=
  symRun_sound b_setup at_setup s hp ho

def c_group := window CODE_ht_tree 23 4
theorem at_group : CodeAt Keygen.image 8440#64 c_group :=
  CodeAt_sub keygen_CODE_ht_tree_at 23 4 (by decide)
abbrev b_group.res : Result :=
  let e0 := (bD (eR .x19) (eR .x6))
  let e1 := (bD (eR .x22) (eR .x6))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := e1, r23 := (eC 0x6000) }, [], []⟩, (.ite .eq e1 e0 (eC 0x2120) (eC 0x2108)), .branch, 4, 10⟩
theorem b_group : (symRun { noAlias := true } c_group 8440#64 5) = some b_group.res := by rfl
def group (s : MachineState) := b_group.res.toState s
theorem run_group (s : MachineState) (hp : s.pc = 8440#64) (ho : b_group.res.obligs s) :
    Steps Keygen.image s b_group.res.steps b_group.res.cycles (group s) :=
  symRun_sound b_group at_group s hp ho

def c_load := window CODE_ht_tree 27 6
theorem at_load : CodeAt Keygen.image 8456#64 c_load :=
  CodeAt_sub keygen_CODE_ht_tree_at 27 6 (by decide)
abbrev b_load.res : Result :=
  let e0 := (bA (eR .x23) (eC 0xfffffffffffffc00))
  ⟨⟨{ RegFile.init with r1 := (eC 0x2120), r10 := (eR .x8), r11 := (eR .x9), r13 := (.ld (bA (eR .x21) (eC 8))), r14 := e0, r23 := e0 }, [], [.valid (mA .x21 8) 8]⟩, (eC 0x1d38), .jump, 6, 6⟩
theorem b_load : (symRun { noAlias := true } c_load 8456#64 7) = some b_load.res := by rfl
def load (s : MachineState) := b_load.res.toState s
theorem run_load (s : MachineState) (hp : s.pc = 8456#64) (ho : b_load.res.obligs s) :
    Steps Keygen.image s b_load.res.steps b_load.res.cycles (load s) :=
  symRun_sound b_load at_load s hp ho

def c_save := window CODE_coefs 0 13
theorem at_save : CodeAt Keygen.image 7480#64 c_save :=
  CodeAt_sub keygen_CODE_coefs_at 0 13 (by decide)
abbrev b_save.res : Result :=
  let e0 := (bM (eR .x12) (eC 12))
  let e1 := (bS (eR .x13) e0)
  ⟨⟨{ RegFile.init with r2 := (bA (eR .x2) (eC 0xffffffffffffffb0)), r5 := (eC 12), r6 := e0, r13 := e1 }, [((mA .x2 0xfffffffffffffff0), (eR .x23)), ((mA .x2 0xffffffffffffffe8), (eR .x22)), ((mA .x2 0xffffffffffffffe0), (eR .x21)), ((mA .x2 0xffffffffffffffd8), (eR .x20)), ((mA .x2 0xffffffffffffffd0), (eR .x19)), ((mA .x2 0xffffffffffffffc8), (eR .x18)), ((mA .x2 0xffffffffffffffc0), (eR .x9)), ((mA .x2 0xffffffffffffffb0), (eR .x1))], [.valid (mA .x2 0xfffffffffffffff0) 8, .valid (mA .x2 0xffffffffffffffe8) 8, .valid (mA .x2 0xffffffffffffffe0) 8, .valid (mA .x2 0xffffffffffffffd8) 8, .valid (mA .x2 0xffffffffffffffd0) 8, .valid (mA .x2 0xffffffffffffffc8) 8, .valid (mA .x2 0xffffffffffffffc0) 8, .valid (mA .x2 0xffffffffffffffb0) 8]⟩, (.ite .ltu e1 (eC 12) (eC 0x1d70) (eC 0x1d6c)), .branch, 13, 16⟩
theorem b_save : (symRun { noAlias := true } c_save 7480#64 14) = some b_save.res := by rfl
def save (s : MachineState) := b_save.res.toState s
theorem run_save (s : MachineState) (hp : s.pc = 7480#64) (ho : b_save.res.obligs s) :
    Steps Keygen.image s b_save.res.steps b_save.res.cycles (save s) :=
  symRun_sound b_save at_save s hp ho

def c_seed := window CODE_coefs 13 28
theorem at_seed : CodeAt Keygen.image 7532#64 c_seed :=
  CodeAt_sub keygen_CODE_coefs_at 13 28 (by decide)
abbrev b_seed.res : Result :=
  let e0 := (bL (eR .x10) (eC 12))
  let e1 := (bL (eR .x12) (eC 16))
  let e2 := (bO e0 e1)
  let e3 := (bO e2 (eC 1))
  let e4 := (bL (eR .x5) (eC 6))
  let e5 := (bA (eR .x14) e4)
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := e3, r7 := (eC 0x10000000), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x4000), r13 := (eR .x5), r16 := (eC 0x1000), r18 := (eC 0x4000), r19 := (eR .x14), r20 := (bA e5 (eC 32)) }, [((mN 0x1000), e3), ((mN 0x1038), (eC 0)), ((mN 0x1030), (eC 0)), ((mN 0x1028), (eC 0)), ((mN 0x1020), (eC 0)), ((mN 0x1018), (.ld (eC 24))), ((mN 0x1010), (.ld (eC 16))), ((mN 0x1008), (eR .x11)), ((mA .x14 0x320), e5)], [.ne (mN 24) (mA .x14 0x320), .ne (mN 16) (mA .x14 0x320), .valid (mA .x14 0x320) 8]⟩, (eC 0x1dd8), .ecall, 27, 27⟩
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
  let e0 := (bA (eR .x13) (eC 0xffffffffffffffff))
  ⟨⟨{ RegFile.init with r6 := (bA (eR .x6) (eR .x7)), r9 := (bA (eR .x12) (eC 24)), r12 := (bA (eR .x12) (eC 32)), r13 := e0 }, [], []⟩, (.ite .ge e0 (eC 0) (eC 0x1dd4) (eC 0x1df0)), .branch, 5, 5⟩
theorem b_back : (symRun { noAlias := true } c_back 7644#64 6) = some b_back.res := by rfl
def back (s : MachineState) := b_back.res.toState s
theorem run_back (s : MachineState) (hp : s.pc = 7644#64) (ho : b_back.res.obligs s) :
    Steps Keygen.image s b_back.res.steps b_back.res.cycles (back s) :=
  symRun_sound b_back at_back s hp ho

def c_slot := window CODE_coefs 39 2
theorem at_slot : CodeAt Keygen.image 7636#64 c_slot :=
  CodeAt_sub keygen_CODE_coefs_at 39 2 (by decide)
abbrev b_slot.res : Result :=
  ⟨⟨RegFile.init, [((mA .x16 0), (eR .x6))], [.valid (mA .x16 0) 8]⟩, (eC 0x1dd8), .ecall, 1, 1⟩
theorem b_slot : (symRun { noAlias := true } c_slot 7636#64 3) = some b_slot.res := by rfl
def slot (s : MachineState) := b_slot.res.toState s
theorem run_slot (s : MachineState) (hp : s.pc = 7636#64) (ho : b_slot.res.obligs s) :
    Steps Keygen.image s b_slot.res.steps b_slot.res.cycles (slot s) :=
  symRun_sound b_slot at_slot s hp ho
theorem fetch_slot (s : MachineState) (ho : b_slot.res.obligs s) :
    fetch Keygen.image (slot s) = some (.base .ECALL) :=
  symRun_ecall b_slot at_slot s ho rfl
end Alias29.Images.KeyFloor
