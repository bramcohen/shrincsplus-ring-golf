import Alias29StartBlocks
import Alias29ColumnAudit
namespace Alias29.Images.KeyFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false

def c_launch := window CODE_kg_start 0 8
theorem at_launch : CodeAt Keygen.image 4096#64 c_launch :=
  CodeAt_sub keygen_CODE_kg_start_at 0 8 (by decide)
abbrev b_launch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1020#64), r10 := (.c 3#64), r11 := (.c 0#64), r12 := (.c 0x50000#64), r13 := (.c 0xffffffffffffffff#64), r14 := (.c 0xffffffffffffffff#64), r15 := (.reg .x2), r16 := (.bin .add (.reg .x2) (.c 128#64)) }, [], []⟩, (.c 0x209c#64), .jump, 8, 8⟩
theorem b_launch : (symRun { noAlias := true } c_launch 4096#64 9) = some b_launch.res := by rfl
def launch (s : MachineState) := b_launch.res.toState s
theorem run_launch (s : MachineState) (hp : s.pc = 4096#64) (ho : b_launch.res.obligs s) :
    Steps Keygen.image s b_launch.res.steps b_launch.res.cycles (launch s) :=
  symRun_sound b_launch at_launch s hp ho

def c_setup := window CODE_ht_tree 0 23
theorem at_setup : CodeAt Keygen.image 8348#64 c_setup :=
  CodeAt_sub keygen_CODE_ht_tree_at 0 23 (by decide)
abbrev b_setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffff90#64)), r5 := (.c 0#64), r6 := (.c 12#64), r8 := (.reg .x10), r9 := (.reg .x11), r18 := (.reg .x12), r19 := (.reg .x13), r20 := (.reg .x14), r21 := (.reg .x15), r22 := (.c 0#64) }, [(⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩, (.reg .x16)), (⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x25)), (⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x24)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩ 8]⟩, (.c 0x20f8#64), .branch, 23, 26⟩
theorem b_setup : (symRun { noAlias := true } c_setup 8348#64 24) = some b_setup.res := by rfl
def setup (s : MachineState) := b_setup.res.toState s
theorem run_setup (s : MachineState) (hp : s.pc = 8348#64) (ho : b_setup.res.obligs s) :
    Steps Keygen.image s b_setup.res.steps b_setup.res.cycles (setup s) :=
  symRun_sound b_setup at_setup s hp ho

def c_group := window CODE_ht_tree 23 4
theorem at_group : CodeAt Keygen.image 8440#64 c_group :=
  CodeAt_sub keygen_CODE_ht_tree_at 23 4 (by decide)
abbrev b_group.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .divu (.reg .x19) (.reg .x6))
  let e1 : E := (.bin .divu (.reg .x22) (.reg .x6))
  ⟨⟨{ RegFile.init with r5 := e0, r12 := e1, r23 := (.c 0x6000#64) }, [], []⟩, (.ite .eq e1 e0 (.c 0x2120#64) (.c 0x2108#64)), .branch, 4, 10⟩
theorem b_group : (symRun { noAlias := true } c_group 8440#64 5) = some b_group.res := by rfl
def group (s : MachineState) := b_group.res.toState s
theorem run_group (s : MachineState) (hp : s.pc = 8440#64) (ho : b_group.res.obligs s) :
    Steps Keygen.image s b_group.res.steps b_group.res.cycles (group s) :=
  symRun_sound b_group at_group s hp ho

def c_load := window CODE_ht_tree 27 6
theorem at_load : CodeAt Keygen.image 8456#64 c_load :=
  CodeAt_sub keygen_CODE_ht_tree_at 27 6 (by decide)
abbrev b_load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x23) (.c 0xfffffffffffffc00#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x2120#64), r10 := (.reg .x8), r11 := (.reg .x9), r13 := (.ld (.bin .add (.reg .x21) (.c 8#64))), r14 := e0, r23 := e0 }, [], [.valid ⟨(some (.reg .x21)), 8#64⟩ 8]⟩, (.c 0x1d38#64), .jump, 6, 6⟩
theorem b_load : (symRun { noAlias := true } c_load 8456#64 7) = some b_load.res := by rfl
def load (s : MachineState) := b_load.res.toState s
theorem run_load (s : MachineState) (hp : s.pc = 8456#64) (ho : b_load.res.obligs s) :
    Steps Keygen.image s b_load.res.steps b_load.res.cycles (load s) :=
  symRun_sound b_load at_load s hp ho

def c_save := window CODE_coefs 0 13
theorem at_save : CodeAt Keygen.image 7480#64 c_save :=
  CodeAt_sub keygen_CODE_coefs_at 0 13 (by decide)
abbrev b_save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x12) (.c 12#64))
  let e1 : E := (.bin .sub (.reg .x13) e0)
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffffb0#64)), r5 := (.c 12#64), r6 := e0, r13 := e1 }, [(⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8]⟩, (.ite .ltu e1 (.c 12#64) (.c 0x1d70#64) (.c 0x1d6c#64)), .branch, 13, 16⟩
theorem b_save : (symRun { noAlias := true } c_save 7480#64 14) = some b_save.res := by rfl
def save (s : MachineState) := b_save.res.toState s
theorem run_save (s : MachineState) (hp : s.pc = 7480#64) (ho : b_save.res.obligs s) :
    Steps Keygen.image s b_save.res.steps b_save.res.cycles (save s) :=
  symRun_sound b_save at_save s hp ho

def c_seed := window CODE_coefs 13 28
theorem at_seed : CodeAt Keygen.image 7532#64 c_seed :=
  CodeAt_sub keygen_CODE_coefs_at 13 28 (by decide)
abbrev b_seed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x10) (.c 12#64))
  let e1 : E := (.bin .sll (.reg .x12) (.c 16#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .or e2 (.c 1#64))
  let e4 : E := (.bin .sll (.reg .x5) (.c 6#64))
  let e5 : E := (.bin .add (.reg .x14) e4)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e3, r7 := (.c 0x10000000#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x4000#64), r13 := (.reg .x5), r16 := (.c 0x1000#64), r18 := (.c 0x4000#64), r19 := (.reg .x14), r20 := (.bin .add e5 (.c 32#64)) }, [(⟨none, 0x1000#64⟩, e3), (⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.c 0#64)), (⟨none, 0x1020#64⟩, (.c 0#64)), (⟨none, 0x1018#64⟩, (.ld (.c 24#64))), (⟨none, 0x1010#64⟩, (.ld (.c 16#64))), (⟨none, 0x1008#64⟩, (.reg .x11)), (⟨(some (.reg .x14)), 0x320#64⟩, e5)], [.ne ⟨none, 24#64⟩ ⟨(some (.reg .x14)), 0x320#64⟩, .ne ⟨none, 16#64⟩ ⟨(some (.reg .x14)), 0x320#64⟩, .valid ⟨(some (.reg .x14)), 0x320#64⟩ 8]⟩, (.c 0x1dd8#64), .ecall, 27, 27⟩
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
abbrev b_back.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x13) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x6) (.reg .x7)), r9 := (.bin .add (.reg .x12) (.c 24#64)), r12 := (.bin .add (.reg .x12) (.c 32#64)), r13 := e0 }, [], []⟩, (.ite .ge e0 (.c 0#64) (.c 0x1dd4#64) (.c 0x1df0#64)), .branch, 5, 5⟩
theorem b_back : (symRun { noAlias := true } c_back 7644#64 6) = some b_back.res := by rfl
def back (s : MachineState) := b_back.res.toState s
theorem run_back (s : MachineState) (hp : s.pc = 7644#64) (ho : b_back.res.obligs s) :
    Steps Keygen.image s b_back.res.steps b_back.res.cycles (back s) :=
  symRun_sound b_back at_back s hp ho

def c_slot := window CODE_coefs 39 2
theorem at_slot : CodeAt Keygen.image 7636#64 c_slot :=
  CodeAt_sub keygen_CODE_coefs_at 39 2 (by decide)
abbrev b_slot.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x16)), 0#64⟩, (.reg .x6))], [.valid ⟨(some (.reg .x16)), 0#64⟩ 8]⟩, (.c 0x1dd8#64), .ecall, 1, 1⟩
theorem b_slot : (symRun { noAlias := true } c_slot 7636#64 3) = some b_slot.res := by rfl
def slot (s : MachineState) := b_slot.res.toState s
theorem run_slot (s : MachineState) (hp : s.pc = 7636#64) (ho : b_slot.res.obligs s) :
    Steps Keygen.image s b_slot.res.steps b_slot.res.cycles (slot s) :=
  symRun_sound b_slot at_slot s hp ho
theorem fetch_slot (s : MachineState) (ho : b_slot.res.obligs s) :
    fetch Keygen.image (slot s) = some (.base .ECALL) :=
  symRun_ecall b_slot at_slot s ho rfl
end Alias29.Images.KeyFloor
