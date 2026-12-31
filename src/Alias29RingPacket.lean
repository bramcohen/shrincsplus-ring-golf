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

abbrev putSeed.res : Result := eval% ((symRun {} (part 100 13) (pc 100) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem putSeed : (symRun {} (part 100 13) (pc 100) 60) = some putSeed.res := Eq.refl (some putSeed.res)
#print axioms putSeed
abbrev putPair.res : Result := eval% ((symRun {} (part 136 21) (pc 136) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem putPair : (symRun {} (part 136 21) (pc 136) 60) = some putPair.res := Eq.refl (some putPair.res)
#print axioms putPair
abbrev putOne.res : Result := eval% ((symRun {} (part 169 13) (pc 169) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem putOne : (symRun {} (part 169 13) (pc 169) 60) = some putOne.res := Eq.refl (some putOne.res)
#print axioms putOne
abbrev getSeed.res : Result := eval% ((symRun {} (part 114 5) (pc 114) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem getSeed : (symRun {} (part 114 5) (pc 114) 60) = some getSeed.res := Eq.refl (some getSeed.res)
#print axioms getSeed
abbrev getPair.res : Result := eval% ((symRun {} (part 158 10) (pc 158) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem getPair : (symRun {} (part 158 10) (pc 158) 60) = some getPair.res := Eq.refl (some getPair.res)
#print axioms getPair
abbrev getOne.res : Result := eval% ((symRun {} (part 183 10) (pc 183) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem getOne : (symRun {} (part 183 10) (pc 183) 60) = some getOne.res := Eq.refl (some getOne.res)
#print axioms getOne
theorem sameCode : part 169 13 = part 100 13 := by decide +kernel
theorem sameInput : putOne.res.st = putSeed.res.st := rfl

theorem inputReady (s : MachineState) {hdr serial : Word} {x y : Node} (p : Port s hdr)
    (buf : ∀ j < 8, s.getMem (4096#64 + BitVec.ofNat 64 (8*j)) = packet hdr serial x y j) :
    hashInput s = ringQ hdr serial x y :=
  hashInput_eq_mkQuery s 4096#64 1 le_rfl (packet hdr serial x y) p.src p.len (by decide) (by decide) buf
#print axioms inputReady
end Alias29.Images.Ring
