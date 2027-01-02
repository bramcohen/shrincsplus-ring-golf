import Alias29SymIrAbbrev
import Alias29RingSetup
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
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

abbrev putSeed.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bL (eR .x13) (eC 63))), ((mA .x10 32), (eC 0)), ((mA .x10 24), (eC 0)), ((mA .x10 8), (eR .x28))], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x3054), .endOfCode, 13, 13⟩
theorem putSeed : (symRun {} (part 100 13) (pc 100) 60) = some putSeed.res := by rfl
abbrev putPair.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bO (bO (bR (eR .x17) (eC 2)) (bL (eR .x18) (eC 62))) (bL (eR .x13) (eC 63)))), ((mA .x10 32), (bO (bR (eR .x16) (eC 2)) (bL (eR .x17) (eC 62)))), ((mA .x10 24), (bL (eR .x16) (eC 62))), ((mA .x10 8), (eR .x28))], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x3104), .endOfCode, 21, 21⟩
theorem putPair : (symRun {} (part 136 21) (pc 136) 60) = some putPair.res := by rfl
abbrev putOne.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bL (eR .x13) (eC 63))), ((mA .x10 32), (eC 0)), ((mA .x10 24), (eC 0)), ((mA .x10 8), (eR .x28))], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x3168), .endOfCode, 13, 13⟩
theorem putOne : (symRun {} (part 169 13) (pc 169) 60) = some putOne.res := by rfl
abbrev getSeed.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (eC 135), r13 := (.ld (eR .x12)), r14 := (.ld (bA (eR .x12) (eC 8))), r15 := (eC 0) }, [], [.valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x3194), .jump, 5, 5⟩
theorem getSeed : (symRun {} (part 114 5) (pc 114) 60) = some getSeed.res := by rfl
abbrev getPair.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bE e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x3194), .jump, 10, 13⟩
theorem getPair : (symRun {} (part 158 10) (pc 158) 60) = some getPair.res := by rfl
abbrev getOne.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bE e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r3 := (eC 131), r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x3194), .endOfCode, 10, 13⟩
theorem getOne : (symRun {} (part 183 10) (pc 183) 60) = some getOne.res := by rfl
theorem sameCode : part 169 13 = part 100 13 := by decide +kernel
theorem sameInput : putOne.res.st = putSeed.res.st := rfl

theorem inputReady (s : MachineState) {hdr serial : Word} {x y : Node} (p : Port s hdr)
    (buf : ∀ j < 8, s.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = packet hdr serial x y j) :
    hashInput s = ringQ hdr serial x y :=
  hashInput_eq_mkQuery s 4096#64 1 le_rfl (packet hdr serial x y) p.src p.len (by decide) (by decide) buf
#print axioms inputReady
end Alias29.Images.Ring
