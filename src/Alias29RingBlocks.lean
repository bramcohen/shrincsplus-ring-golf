import Alias29SymIrAbbrev
import Alias29PreLink
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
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
abbrev spill.res : Result :=
  ⟨⟨{ RegFile.init with r2 := (bA (eR .x2) (eC 0xffffffffffffff90)) }, [((mA .x2 0xffffffffffffffa0), (eR .x27)), ((mA .x2 0xffffffffffffff98), (eR .x26)), ((mA .x2 0xffffffffffffff90), (eR .x25)), ((mA .x2 0xfffffffffffffff8), (eR .x24)), ((mA .x2 0xfffffffffffffff0), (eR .x23)), ((mA .x2 0xffffffffffffffe8), (eR .x22)), ((mA .x2 0xffffffffffffffe0), (eR .x21)), ((mA .x2 0xffffffffffffffd8), (eR .x20)), ((mA .x2 0xffffffffffffffd0), (eR .x19)), ((mA .x2 0xffffffffffffffc8), (eR .x18)), ((mA .x2 0xffffffffffffffc0), (eR .x9)), ((mA .x2 0xffffffffffffffb8), (eR .x8)), ((mA .x2 0xffffffffffffffb0), (eR .x1))], [.valid (mA .x2 0xffffffffffffffa0) 8, .valid (mA .x2 0xffffffffffffff98) 8, .valid (mA .x2 0xffffffffffffff90) 8, .valid (mA .x2 0xfffffffffffffff8) 8, .valid (mA .x2 0xfffffffffffffff0) 8, .valid (mA .x2 0xffffffffffffffe8) 8, .valid (mA .x2 0xffffffffffffffe0) 8, .valid (mA .x2 0xffffffffffffffd8) 8, .valid (mA .x2 0xffffffffffffffd0) 8, .valid (mA .x2 0xffffffffffffffc8) 8, .valid (mA .x2 0xffffffffffffffc0) 8, .valid (mA .x2 0xffffffffffffffb8) 8, .valid (mA .x2 0xffffffffffffffb0) 8]⟩, (eC 0x2ecc), .endOfCode, 15, 15⟩
theorem spill : (symRun {} (part 0 15) (pc 0) 60) = some spill.res := by rfl
abbrev init.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := (.ld (eC 0x1110)), r7 := (.ld (eC 0x1108)), r8 := (eC 0x1440), r9 := (eC 0), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040), r23 := (eC 0x801), r24 := (eC 0xfffd38), r25 := (eC 46) }, [((mN 0x1010), (eC 0)), ((mN 0x1000), (bO (bL (.ld (eC 0x10e0)) (eC 8)) (eC 231)))], []⟩, (eC 0x2f18), .endOfCode, 19, 19⟩
theorem init : (symRun {} (part 15 19) (pc 15) 60) = some init.res := by rfl
abbrev turn.res : Result :=
  let e0 := (bL (eR .x6) (eC 1))
  let e1 := (bN (eR .x7) (eC 1))
  let e2 := (bA e0 e1)
  let e3 := (bX e2 (eC 1))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (bR (eR .x7) (eC 1)), r26 := e1, r27 := e3 }, [], []⟩, (.ite .ltu e3 (eR .x23) (eC 0x2f34) (eC 0x2f30)), .branch, 6, 6⟩
theorem turn : (symRun {} (part 34 6) (pc 34) 60) = some turn.res := by rfl
abbrev reduceS.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bS (eR .x27) (eR .x23)) }, [], []⟩, (eC 0x2f34), .endOfCode, 1, 1⟩
theorem reduceS : (symRun {} (part 40 1) (pc 40) 60) = some reduceS.res := by rfl
abbrev condO.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (eR .x6) (eR .x23) (eC 0x2f3c) (eC 0x2f38)), .branch, 1, 1⟩
theorem condO : (symRun {} (part 41 1) (pc 41) 60) = some condO.res := by rfl
abbrev reduceO.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (bS (eR .x6) (eR .x23)) }, [], []⟩, (eC 0x2f3c), .endOfCode, 1, 1⟩
theorem reduceO : (symRun {} (part 42 1) (pc 42) 60) = some reduceO.res := by rfl
abbrev save.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bA (eR .x24) (eR .x9)) }, [((mA .x8 0), (.bin (.st .b 4) (.bin (.st .h 2) (.bin (.st .h 0) (.ld (eR .x8)) (eR .x6)) (eR .x27)) (eR .x26)))], [.valid (mA .x8 4) 1, .valid (mA .x8 2) 2, .align8 (eR .x8), .valid (mA .x8 0) 2]⟩, (eC 0x2f4c), .endOfCode, 4, 4⟩
theorem save : (symRun {} (part 43 4) (pc 43) 60) = some save.res := by rfl
abbrev saveC.res : Result :=
  ⟨⟨{ RegFile.init with r27 := (bA (eR .x10) (eR .x9)) }, [((mA .x8 0), (.bin (.st .b 5) (.ld (eR .x8)) (eR .x27)))], [.align8 (eR .x8), .valid (mA .x8 5) 1]⟩, (eC 0x2f58), .endOfCode, 2, 2⟩
theorem saveC : (symRun {} (part 48 2) (pc 48) 60) = some saveC.res := by rfl
abbrev saveD.res : Result :=
  let e0 := (bA (eR .x9) (eC 1))
  ⟨⟨{ RegFile.init with r8 := (bA (eR .x8) (eC 8)), r9 := e0 }, [((mA .x8 0), (.bin (.st .b 6) (.ld (eR .x8)) (eR .x27)))], [.align8 (eR .x8), .valid (mA .x8 6) 1]⟩, (.ite .ltu e0 (eR .x25) (eC 0x2f18) (eC 0x2f6c)), .branch, 4, 4⟩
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
