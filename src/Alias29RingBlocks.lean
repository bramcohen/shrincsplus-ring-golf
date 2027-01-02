import Alias29PreLink
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Sections
set_option maxHeartbeats 300000
set_option maxRecDepth 4200
abbrev code := unpack 32 270 CODE_bgs_sign
abbrev pc (i : Nat) := Sign.PC_CODE_bgs_sign + BitVec.ofNat 64 (4*i)
abbrev part (i n : Nat) := (code.drop i).take n
theorem run (i n : Nat) {r : Result} (h : symRun {} (part i n) (pc i) 60 = some r)
    (hi : i+n ≤ code.length) (s : MachineState) (hp : s.pc = pc i) (o : r.obligs s) :
    Steps Sign.image s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub sign_CODE_bgs_sign_at i n hi) s hp o
abbrev spill.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffff90#64)) }, [(⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩, (.reg .x27)), (⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩, (.reg .x26)), (⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩, (.reg .x25)), (⟨(some (.reg .x2)), 0xfffffffffffffff8#64⟩, (.reg .x24)), (⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffff8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffff0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffe0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8]⟩, (.c 0x2ecc#64), .endOfCode, 15, 15⟩
theorem spill : (symRun {} (part 0 15) (pc 0) 60) = some spill.res := by rfl
abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.ld (.c 0x1110#64)), r7 := (.ld (.c 0x1108#64)), r8 := (.c 0x1440#64), r9 := (.c 0#64), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r23 := (.c 0x801#64), r24 := (.c 0xfffd38#64), r25 := (.c 46#64) }, [(⟨none, 0x1010#64⟩, (.c 0#64)), (⟨none, 0x1000#64⟩, (.bin .or (.bin .sll (.ld (.c 0x10e0#64)) (.c 8#64)) (.c 231#64)))], []⟩, (.c 0x2f18#64), .endOfCode, 19, 19⟩
theorem init : (symRun {} (part 15 19) (pc 15) 60) = some init.res := by rfl
abbrev turn.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x6) (.c 1#64))
  let e1 : E := (.bin .and (.reg .x7) (.c 1#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .xor e2 (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.bin .srl (.reg .x7) (.c 1#64)), r26 := e1, r27 := e3 }, [], []⟩, (.ite .ltu e3 (.reg .x23) (.c 0x2f34#64) (.c 0x2f30#64)), .branch, 6, 6⟩
theorem turn : (symRun {} (part 34 6) (pc 34) 60) = some turn.res := by rfl
abbrev reduceS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .sub (.reg .x27) (.reg .x23)) }, [], []⟩, (.c 0x2f34#64), .endOfCode, 1, 1⟩
theorem reduceS : (symRun {} (part 40 1) (pc 40) 60) = some reduceS.res := by rfl
abbrev condO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x6) (.reg .x23) (.c 0x2f3c#64) (.c 0x2f38#64)), .branch, 1, 1⟩
theorem condO : (symRun {} (part 41 1) (pc 41) 60) = some condO.res := by rfl
abbrev reduceO.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.reg .x6) (.reg .x23)) }, [], []⟩, (.c 0x2f3c#64), .endOfCode, 1, 1⟩
theorem reduceO : (symRun {} (part 42 1) (pc 42) 60) = some reduceO.res := by rfl
abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x24) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 4) (.bin (.st .h 2) (.bin (.st .h 0) (.ld (.reg .x8)) (.reg .x6)) (.reg .x27)) (.reg .x26)))], [.valid ⟨(some (.reg .x8)), 4#64⟩ 1, .valid ⟨(some (.reg .x8)), 2#64⟩ 2, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 2]⟩, (.c 0x2f4c#64), .endOfCode, 4, 4⟩
theorem save : (symRun {} (part 43 4) (pc 43) 60) = some save.res := by rfl
abbrev saveC.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .add (.reg .x10) (.reg .x9)) }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 5) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 5#64⟩ 1]⟩, (.c 0x2f58#64), .endOfCode, 2, 2⟩
theorem saveC : (symRun {} (part 48 2) (pc 48) 60) = some saveC.res := by rfl
abbrev saveD.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 1#64))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 8#64)), r9 := e0 }, [(⟨(some (.reg .x8)), 0#64⟩, (.bin (.st .b 6) (.ld (.reg .x8)) (.reg .x27)))], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 6#64⟩ 1]⟩, (.ite .ltu e0 (.reg .x25) (.c 0x2f18#64) (.c 0x2f6c#64)), .branch, 4, 4⟩
theorem saveD : (symRun {} (part 51 4) (pc 51) 60) = some saveD.res := by rfl
def read (s : MachineState) (off : Word) :=
  (s.setReg .x27 ((s.getByte (s.getReg .x27 + off)).zeroExtend 64)).setPC (s.pc+4)
theorem readC (s : MachineState) (hp : s.pc = pc 47)
    (ho : accessValid (s.getReg .x27 + 0) 1 = true) :
    Steps Sign.image s 1 1 (read s 0) := by
  have h : CodeAt Sign.image (pc 47) [0xdcd83#32] := CodeAt.sub sign_CODE_bgs_sign_at 47 1 (by decide)
  exact Steps.of_lbu (off:=0) ((h.fetch s hp).trans rfl) ho
theorem readD (s : MachineState) (hp : s.pc = pc 50)
    (ho : accessValid (s.getReg .x27 + 1024) 1 = true) :
    Steps Sign.image s 1 1 (read s 1024) := by
  have h : CodeAt Sign.image (pc 50) [0x400dcd83#32] := CodeAt.sub sign_CODE_bgs_sign_at 50 1 (by decide)
  exact Steps.of_lbu (off:=1024) ((h.fetch s hp).trans rfl) ho
end Alias29.Images.Ring
