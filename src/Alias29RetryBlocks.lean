import Alias29CallLive
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 230000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}

def c240 := window CODE_sg_start 240 1
theorem at240 : CodeAt Sign.image 5056#64 c240 :=
  CodeAt_sub sign_CODE_sg_start_at 240 1 (by decide)
abbrev b240.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x13c4#64) }, [], []⟩, (.c 0x41f4#64), .jump, 1, 1⟩
theorem b240 : (symRun {} c240 5056#64 2) = some b240.res := by rfl
def st240 (s : MachineState) := b240.res.toState s
theorem run240 (s : MachineState) (hp : s.pc = 5056#64) (ho : b240.res.obligs s) :
    Steps Sign.image s 1 1 (st240 s) := symRun_sound b240 at240 s hp ho
def c241 := window CODE_sg_start 241 1
theorem at241 : CodeAt Sign.image 5060#64 c241 :=
  CodeAt_sub sign_CODE_sg_start_at 241 1 (by decide)
abbrev b241.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x16) (.c 0#64) (.c 0x143c#64) (.c 0x13c8#64)), .branch, 1, 1⟩
theorem b241 : (symRun {} c241 5060#64 2) = some b241.res := by rfl
def st241 (s : MachineState) := b241.res.toState s
theorem run241 (s : MachineState) (hp : s.pc = 5060#64) (ho : b241.res.obligs s) :
    Steps Sign.image s 1 1 (st241 s) := symRun_sound b241 at241 s hp ho
def c242 := window CODE_sg_start 242 1
theorem at242 : CodeAt Sign.image 5064#64 c242 :=
  CodeAt_sub sign_CODE_sg_start_at 242 1 (by decide)
abbrev b242.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x13cc#64) }, [], []⟩, (.c 0x34a8#64), .jump, 1, 1⟩
theorem b242 : (symRun {} c242 5064#64 2) = some b242.res := by rfl
def st242 (s : MachineState) := b242.res.toState s
theorem run242 (s : MachineState) (hp : s.pc = 5064#64) (ho : b242.res.obligs s) :
    Steps Sign.image s 1 1 (st242 s) := symRun_sound b242 at242 s hp ho
def c243 := window CODE_sg_start 243 1
theorem at243 : CodeAt Sign.image 5068#64 c243 :=
  CodeAt_sub sign_CODE_sg_start_at 243 1 (by decide)
abbrev b243.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .lt (.reg .x10) (.c 0#64) (.c 0x1460#64) (.c 0x13d0#64)), .branch, 1, 1⟩
theorem b243 : (symRun {} c243 5068#64 2) = some b243.res := by rfl
def st243 (s : MachineState) := b243.res.toState s
theorem run243 (s : MachineState) (hp : s.pc = 5068#64) (ho : b243.res.obligs s) :
    Steps Sign.image s 1 1 (st243 s) := symRun_sound b243 at243 s hp ho
def c244 := window CODE_sg_start 244 2
theorem at244 : CodeAt Sign.image 5072#64 c244 :=
  CodeAt_sub sign_CODE_sg_start_at 244 2 (by decide)
abbrev b244.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 4#64) }, [], []⟩, (.ite .eq (.reg .x10) (.c 4#64) (.c 0x1454#64) (.c 0x13d8#64)), .branch, 2, 2⟩
theorem b244 : (symRun {} c244 5072#64 3) = some b244.res := by rfl
def st244 (s : MachineState) := b244.res.toState s
theorem run244 (s : MachineState) (hp : s.pc = 5072#64) (ho : b244.res.obligs s) :
    Steps Sign.image s 2 2 (st244 s) := symRun_sound b244 at244 s hp ho
def c246 := window CODE_sg_start 246 2
theorem at246 : CodeAt Sign.image 5080#64 c246 :=
  CodeAt_sub sign_CODE_sg_start_at 246 2 (by decide)
abbrev b246.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 3#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 3#64) (.c 0x1408#64) (.c 0x13e0#64)), .branch, 2, 2⟩
theorem b246 : (symRun {} c246 5080#64 3) = some b246.res := by rfl
def st246 (s : MachineState) := b246.res.toState s
theorem run246 (s : MachineState) (hp : s.pc = 5080#64) (ho : b246.res.obligs s) :
    Steps Sign.image s 2 2 (st246 s) := symRun_sound b246 at246 s hp ho
def c248 := window CODE_sg_start 248 10
theorem at248 : CodeAt Sign.image 5088#64 c248 :=
  CodeAt_sub sign_CODE_sg_start_at 248 10 (by decide)
abbrev b248.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x24) (.c 6#64))
  let e1 : E := (.bin .sll e0 (.c 3#64))
  let e2 : E := (.bin .add e1 (.c 0x60000#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .sll (.c 1#64) (.reg .x24))
  let e5 : E := (.bin .or e3 e4)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.c 0x60000#64), r28 := e5, r29 := e4 }, [(⟨(some e1), 0x60000#64⟩, e5)], [.valid ⟨(some e1), 0x60000#64⟩ 8]⟩, (.c 0x143c#64), .jump, 10, 10⟩
theorem b248 : (symRun {} c248 5088#64 11) = some b248.res := by rfl
def st248 (s : MachineState) := b248.res.toState s
theorem run248 (s : MachineState) (hp : s.pc = 5088#64) (ho : b248.res.obligs s) :
    Steps Sign.image s 10 10 (st248 s) := symRun_sound b248 at248 s hp ho
def c258 := window CODE_sg_start 258 2
theorem at258 : CodeAt Sign.image 5128#64 c258 :=
  CodeAt_sub sign_CODE_sg_start_at 258 2 (by decide)
abbrev b258.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 2#64) }, [], []⟩, (.ite .ne (.reg .x10) (.c 2#64) (.c 0x143c#64) (.c 0x1410#64)), .branch, 2, 2⟩
theorem b258 : (symRun {} c258 5128#64 3) = some b258.res := by rfl
def st258 (s : MachineState) := b258.res.toState s
theorem run258 (s : MachineState) (hp : s.pc = 5128#64) (ho : b258.res.obligs s) :
    Steps Sign.image s 2 2 (st258 s) := symRun_sound b258 at258 s hp ho
def c260 := window CODE_sg_start 260 11
theorem at260 : CodeAt Sign.image 5136#64 c260 :=
  CodeAt_sub sign_CODE_sg_start_at 260 11 (by decide)
abbrev b260.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x24) (.c 9#64))
  let e1 : E := (.bin .or e0 (.reg .x25))
  let e2 : E := (.bin .srl e1 (.c 6#64))
  let e3 : E := (.bin .sll e2 (.c 3#64))
  let e4 : E := (.bin .add e3 (.c 0x61000#64))
  let e5 : E := (.ld e4)
  let e6 : E := (.bin .sll (.c 1#64) e1)
  let e7 : E := (.bin .or e5 e6)
  ⟨⟨{ RegFile.init with r6 := e4, r7 := (.c 0x61000#64), r28 := e7, r29 := e1, r30 := e6 }, [(⟨(some e3), 0x61000#64⟩, e7)], [.valid ⟨(some e3), 0x61000#64⟩ 8]⟩, (.c 0x143c#64), .endOfCode, 11, 11⟩
theorem b260 : (symRun {} c260 5136#64 12) = some b260.res := by rfl
def st260 (s : MachineState) := b260.res.toState s
theorem run260 (s : MachineState) (hp : s.pc = 5136#64) (ho : b260.res.obligs s) :
    Steps Sign.image s 11 11 (st260 s) := symRun_sound b260 at260 s hp ho
def c271 := window CODE_sg_start 271 3
theorem at271 : CodeAt Sign.image 5180#64 c271 :=
  CodeAt_sub sign_CODE_sg_start_at 271 3 (by decide)
abbrev b271.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x20) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := (.c 25#64), r20 := e0 }, [], []⟩, (.ite .ltu (.c 25#64) e0 (.c 0x1454#64) (.c 0x1448#64)), .branch, 3, 3⟩
theorem b271 : (symRun {} c271 5180#64 4) = some b271.res := by rfl
def st271 (s : MachineState) := b271.res.toState s
theorem run271 (s : MachineState) (hp : s.pc = 5180#64) (ho : b271.res.obligs s) :
    Steps Sign.image s 3 3 (st271 s) := symRun_sound b271 at271 s hp ho
def c274 := window CODE_sg_start 274 2
theorem at274 : CodeAt Sign.image 5192#64 c274 :=
  CodeAt_sub sign_CODE_sg_start_at 274 2 (by decide)
abbrev b274.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x18) (.c 1#64))
  ⟨⟨{ RegFile.init with r18 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x19) (.c 0x1144#64) (.c 0x1450#64)), .branch, 2, 2⟩
theorem b274 : (symRun {} c274 5192#64 3) = some b274.res := by rfl
def st274 (s : MachineState) := b274.res.toState s
theorem run274 (s : MachineState) (hp : s.pc = 5192#64) (ho : b274.res.obligs s) :
    Steps Sign.image s 2 2 (st274 s) := symRun_sound b274 at274 s hp ho
def c276 := window CODE_sg_start 276 1
theorem at276 : CodeAt Sign.image 5200#64 c276 :=
  CodeAt_sub sign_CODE_sg_start_at 276 1 (by decide)
abbrev b276.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0x1454#64), .jump, 1, 1⟩
theorem b276 : (symRun {} c276 5200#64 2) = some b276.res := by rfl
def st276 (s : MachineState) := b276.res.toState s
theorem run276 (s : MachineState) (hp : s.pc = 5200#64) (ho : b276.res.obligs s) :
    Steps Sign.image s 1 1 (st276 s) := symRun_sound b276 at276 s hp ho
def c277 := window CODE_sg_start 277 3
theorem at277 : CodeAt Sign.image 5204#64 c277 :=
  CodeAt_sub sign_CODE_sg_start_at 277 3 (by decide)
abbrev b277.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x145c#64), .ecall, 2, 2⟩
theorem b277 : (symRun {} c277 5204#64 4) = some b277.res := by rfl
def st277 (s : MachineState) := b277.res.toState s
theorem run277 (s : MachineState) (hp : s.pc = 5204#64) (ho : b277.res.obligs s) :
    Steps Sign.image s 2 2 (st277 s) := symRun_sound b277 at277 s hp ho
theorem call277 (s : MachineState) :
    fetch Sign.image (st277 s) = some (.base .ECALL) := symRun_ecall b277 at277 s True.intro rfl
def c280 := window CODE_sg_start 280 1
theorem at280 : CodeAt Sign.image 5216#64 c280 :=
  CodeAt_sub sign_CODE_sg_start_at 280 1 (by decide)
abbrev b280.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x1464#64) }, [], []⟩, (.c 0x38ec#64), .jump, 1, 1⟩
theorem b280 : (symRun {} c280 5216#64 2) = some b280.res := by rfl
def st280 (s : MachineState) := b280.res.toState s
theorem run280 (s : MachineState) (hp : s.pc = 5216#64) (ho : b280.res.obligs s) :
    Steps Sign.image s 1 1 (st280 s) := symRun_sound b280 at280 s hp ho
def c281 := window CODE_sg_start 281 3
theorem at281 : CodeAt Sign.image 5220#64 c281 :=
  CodeAt_sub sign_CODE_sg_start_at 281 3 (by decide)
abbrev b281.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 0#64) }, [], []⟩, (.c 0x146c#64), .ecall, 2, 2⟩
theorem b281 : (symRun {} c281 5220#64 4) = some b281.res := by rfl
def st281 (s : MachineState) := b281.res.toState s
theorem run281 (s : MachineState) (hp : s.pc = 5220#64) (ho : b281.res.obligs s) :
    Steps Sign.image s 2 2 (st281 s) := symRun_sound b281 at281 s hp ho
theorem call281 (s : MachineState) :
    fetch Sign.image (st281 s) = some (.base .ECALL) := symRun_ecall b281 at281 s True.intro rfl
#print axioms run248
#print axioms run260
end Alias29.Images.Retry
