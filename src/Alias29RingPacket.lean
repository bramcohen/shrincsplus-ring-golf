import Alias29RingSetup
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false

def hi (x : Node) := BitVec.ofNat 64 (nodeHiBit x)
/-- One 64-byte call. Position header and position within the row are distinct words. -/
def packet (hdr serial : Word) (x y : Node) : Nat → Word
  | 0 => hdr
  | 1 => serial
  | 2 => 0#64
  | 3 => nodeLo0 y <<< (62:Nat)
  | 4 => (nodeLo0 y >>> (2:Nat)) ||| (nodeLo1 y <<< (62:Nat))
  | 5 => (nodeLo1 y >>> (2:Nat)) ||| (hi y <<< (62:Nat)) ||| (nodeLo0 x <<< (63:Nat))
  | 6 => (nodeLo0 x >>> (1:Nat)) ||| (nodeLo1 x <<< (63:Nat))
  | _ => (nodeLo1 x >>> (1:Nat)) ||| (hi x <<< (63:Nat))

def ringQ (hdr serial : Word) (x y : Node) := mkQuery 1 le_rfl (packet hdr serial x y)
structure Port (s : MachineState) (hdr : Word) : Prop where
  op : s.getReg .x5 = 0#64
  src : s.getReg .x10 = 4096#64
  len : s.getReg .x11 = 64#64
  dst : s.getReg .x12 = 4160#64
  a : s.getMem 4096#64 = hdr
  b : s.getMem 4112#64 = 0#64

theorem Port.valid {s : MachineState} {hdr : Word} (p : Port s hdr) : hashArgumentsValid s = true :=
  hashArgumentsValid_of _ 4096#64 4160#64 1 p.src p.len p.dst le_rfl (by decide) (by decide) (by decide) (by decide)

def puts := [Reg.x6,.x7]
structure Loaded (s t : MachineState) (hdr serial : Word) (x y : Node) : Prop where
  port : Port t hdr
  exactQ : hashInput t = ringQ hdr serial x y
  frame : MemEqOutside Pk.hashBufRange s t
  regs : RegsPreserved puts s t

abbrev putSeed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll (.reg .x13) (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x28))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x3054#64), .endOfCode, 13, 13⟩
theorem putSeed : (symRun {} (part 100 13) (pc 100) 60) = some putSeed.res := by rfl
abbrev putPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .or (.bin .or (.bin .srl (.reg .x17) (.c 2#64)) (.bin .sll (.reg .x18) (.c 62#64))) (.bin .sll (.reg .x13) (.c 63#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.bin .or (.bin .srl (.reg .x16) (.c 2#64)) (.bin .sll (.reg .x17) (.c 62#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.bin .sll (.reg .x16) (.c 62#64))), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x28))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x3104#64), .endOfCode, 21, 21⟩
theorem putPair : (symRun {} (part 136 21) (pc 136) 60) = some putPair.res := by rfl
abbrev putOne.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll (.reg .x13) (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x28))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x3168#64), .endOfCode, 13, 13⟩
theorem putOne : (symRun {} (part 169 13) (pc 169) 60) = some putOne.res := by rfl
abbrev getSeed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 135#64), r13 := (.ld (.reg .x12)), r14 := (.ld (.bin .add (.reg .x12) (.c 8#64))), r15 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x3194#64), .jump, 5, 5⟩
theorem getSeed : (symRun {} (part 114 5) (pc 114) 60) = some getSeed.res := by rfl
abbrev getPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x3194#64), .jump, 10, 13⟩
theorem getPair : (symRun {} (part 158 10) (pc 158) 60) = some getPair.res := by rfl
abbrev getOne.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x3194#64), .endOfCode, 10, 13⟩
theorem getOne : (symRun {} (part 183 10) (pc 183) 60) = some getOne.res := by rfl
theorem sameCode : part 169 13 = part 100 13 := by decide +kernel
theorem sameInput : putOne.res.st = putSeed.res.st := rfl

theorem inputReady (s : MachineState) {hdr serial : Word} {x y : Node} (p : Port s hdr)
    (buf : ∀ j < 8, s.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = packet hdr serial x y j) :
    hashInput s = ringQ hdr serial x y :=
  hashInput_eq_mkQuery s 4096#64 1 le_rfl (packet hdr serial x y) p.src p.len (by decide) (by decide) buf
#print axioms inputReady
end Alias29.Images.Ring
