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
abbrev spill.res : Result := eval% ((symRun {} (part 0 15) (pc 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem spill : (symRun {} (part 0 15) (pc 0) 60) = some spill.res := Eq.refl (some spill.res)
#print axioms spill
abbrev init.res : Result := eval% ((symRun {} (part 15 19) (pc 15) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem init : (symRun {} (part 15 19) (pc 15) 60) = some init.res := Eq.refl (some init.res)
#print axioms init
abbrev turn.res : Result := eval% ((symRun {} (part 34 6) (pc 34) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem turn : (symRun {} (part 34 6) (pc 34) 60) = some turn.res := Eq.refl (some turn.res)
#print axioms turn
abbrev reduceS.res : Result := eval% ((symRun {} (part 40 1) (pc 40) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem reduceS : (symRun {} (part 40 1) (pc 40) 60) = some reduceS.res := Eq.refl (some reduceS.res)
#print axioms reduceS
abbrev condO.res : Result := eval% ((symRun {} (part 41 1) (pc 41) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem condO : (symRun {} (part 41 1) (pc 41) 60) = some condO.res := Eq.refl (some condO.res)
#print axioms condO
abbrev reduceO.res : Result := eval% ((symRun {} (part 42 1) (pc 42) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem reduceO : (symRun {} (part 42 1) (pc 42) 60) = some reduceO.res := Eq.refl (some reduceO.res)
#print axioms reduceO
abbrev save.res : Result := eval% ((symRun {} (part 43 4) (pc 43) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem save : (symRun {} (part 43 4) (pc 43) 60) = some save.res := Eq.refl (some save.res)
#print axioms save
abbrev saveC.res : Result := eval% ((symRun {} (part 48 2) (pc 48) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem saveC : (symRun {} (part 48 2) (pc 48) 60) = some saveC.res := Eq.refl (some saveC.res)
#print axioms saveC
abbrev saveD.res : Result := eval% ((symRun {} (part 51 4) (pc 51) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem saveD : (symRun {} (part 51 4) (pc 51) 60) = some saveD.res := Eq.refl (some saveD.res)
#print axioms saveD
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
