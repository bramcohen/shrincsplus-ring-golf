import Alias29SymIrAbbrev
import Mathlib.Tactic.Eval
import Alias29Fetch
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem choose (s : MachineState) (op : CmpOp) (x y : E) (a b : Word) :
    (E.ite op x y (.c a) (.c b)).eval s = a ∨ (E.ite op x y (.c a) (.c b)).eval s = b := by
  simp only [E.eval]
  split <;> simp

def packed := eval% (Sign.code.foldr (fun x a => x.toNat + (a <<< 32)) 0)
theorem hotWords : Sign.image.code = unpack 32 3322 packed := by
  simp only [Sign.image, Sign.code, packed]

#print axioms hotWords

abbrev p0 := 0x11b8#64
def c0 := window packed 110 12
theorem at0 : CodeAt Sign.image p0 c0 :=
  codeWindow Sign.image p0 packed 3322 110 12 hotWords rfl (by decide) (by decide)
abbrev b0.res : Result :=
  let e0 := (bA (eR .x8) (eR .x18))
  let e1 := (bU e0 (eR .x8))
  let e2 := (bA (eR .x9) e1)
  let e3 := (bL e2 (eC 36))
  let e4 := (bR e3 (eC 36))
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := e0, r7 := e4, r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040) }, [((mN 0x1010), e4), ((mN 0x1008), e0)], []⟩, (eC 0x11e4), .ecall, 11, 11⟩
theorem b0 : (symRun {} c0 p0 13) = some b0.res := by rfl
theorem run0 (s : MachineState) (hp : s.pc = p0) (ho : b0.res.obligs s) :
    Steps Sign.image s 11 11 (b0.res.toState s) :=
  symRun_sound b0 at0 s hp ho
theorem call0 (s : MachineState) (ho : b0.res.obligs s) : fetch Sign.image (b0.res.toState s) = some (.base .ECALL) := symRun_ecall b0 at0 s ho rfl
abbrev p1 := 0x11e8#64
def c1 := window packed 122 3
theorem at1 : CodeAt Sign.image p1 c1 :=
  codeWindow Sign.image p1 packed 3322 122 3 hotWords rfl (by decide) (by decide)
abbrev b1.res : Result :=
  let e0 := (bA (eR .x12) (eC 8))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 14))
  ⟨⟨{ RegFile.init with r6 := e2 }, [], [.valid (mA .x12 8) 8]⟩, (.ite .geu e2 (eR .x3) (eC 0x1344) (eC 0x11f4)), .branch, 3, 3⟩
theorem b1 : (symRun {} c1 p1 4) = some b1.res := by rfl
theorem run1 (s : MachineState) (hp : s.pc = p1) (ho : b1.res.obligs s) :
    Steps Sign.image s 3 3 (b1.res.toState s) :=
  symRun_sound b1 at1 s hp ho
theorem j1 (s : MachineState) : (b1.res.toState s).pc = 4932#64 ∨ (b1.res.toState s).pc = 4596#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p2 := 0x11f4#64
def c2 := window packed 125 3
theorem at2 : CodeAt Sign.image p2 c2 :=
  codeWindow Sign.image p2 packed 3322 125 3 hotWords rfl (by decide) (by decide)
abbrev b2.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 2))
  ⟨⟨{ RegFile.init with r7 := e2 }, [], [.valid (mA .x12 16) 8]⟩, (.ite .geu e2 (eR .x4) (eC 0x1344) (eC 0x1200)), .branch, 3, 3⟩
theorem b2 : (symRun {} c2 p2 4) = some b2.res := by rfl
theorem run2 (s : MachineState) (hp : s.pc = p2) (ho : b2.res.obligs s) :
    Steps Sign.image s 3 3 (b2.res.toState s) :=
  symRun_sound b2 at2 s hp ho
theorem j2 (s : MachineState) : (b2.res.toState s).pc = 4932#64 ∨ (b2.res.toState s).pc = 4608#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p3 := 0x1200#64
def c3 := window packed 128 3
theorem at3 : CodeAt Sign.image p3 c3 :=
  codeWindow Sign.image p3 packed 3322 128 3 hotWords rfl (by decide) (by decide)
abbrev b3.res : Result :=
  let e0 := (bA (eR .x12) (eC 24))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 1))
  ⟨⟨{ RegFile.init with r28 := e2 }, [], [.valid (mA .x12 24) 8]⟩, (.ite .geu e2 (eR .x13) (eC 0x1344) (eC 0x120c)), .branch, 3, 3⟩
theorem b3 : (symRun {} c3 p3 4) = some b3.res := by rfl
theorem run3 (s : MachineState) (hp : s.pc = p3) (ho : b3.res.obligs s) :
    Steps Sign.image s 3 3 (b3.res.toState s) :=
  symRun_sound b3 at3 s hp ho
theorem j3 (s : MachineState) : (b3.res.toState s).pc = 4932#64 ∨ (b3.res.toState s).pc = 4620#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p4 := 0x120c#64
def c4 := window packed 131 5
theorem at4 : CodeAt Sign.image p4 c4 :=
  codeWindow Sign.image p4 packed 3322 131 5 hotWords rfl (by decide) (by decide)
abbrev b4.res : Result :=
  let e0 := (bD (eR .x6) (eR .x14))
  let e1 := (bM e0 (eR .x16))
  let e2 := (bD (eR .x28) (eR .x15))
  let e3 := (bA e1 e2)
  ⟨⟨{ RegFile.init with r7 := e3, r28 := e2 }, [], []⟩, (.ite .geu e3 (eR .x17) (eC 0x1344) (eC 0x1220)), .branch, 5, 14⟩
theorem b4 : (symRun {} c4 p4 6) = some b4.res := by rfl
theorem run4 (s : MachineState) (hp : s.pc = p4) (ho : b4.res.obligs s) :
    Steps Sign.image s 5 14 (b4.res.toState s) :=
  symRun_sound b4 at4 s hp ho
theorem j4 (s : MachineState) : (b4.res.toState s).pc = 4932#64 ∨ (b4.res.toState s).pc = 4640#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p5 := 0x1220#64
def c5 := window packed 136 8
theorem at5 : CodeAt Sign.image p5 c5 :=
  codeWindow Sign.image p5 packed 3322 136 8 hotWords rfl (by decide) (by decide)
abbrev b5.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (bA (bL (bE (eR .x6) (eR .x26)) (eC 2)) (eR .x1)), r11 := (bE (eR .x7) (eR .x24)), r28 := (bM (bE (bD (eR .x7) (eR .x24)) (eC 29)) (eR .x25)), r29 := (eC 29) }, [], []⟩, (eC 0x1240), .endOfCode, 8, 23⟩
theorem b5 : (symRun {} c5 p5 9) = some b5.res := by rfl
theorem run5 (s : MachineState) (hp : s.pc = p5) (ho : b5.res.obligs s) :
    Steps Sign.image s 8 23 (b5.res.toState s) :=
  symRun_sound b5 at5 s hp ho
theorem j5 (s : MachineState) : (b5.res.toState s).pc = 4672#64 := rfl
abbrev p6 := 0x1240#64
def c6 := window packed 144 1
theorem at6 : CodeAt Sign.image p6 c6 :=
  codeWindow Sign.image p6 packed 3322 144 1 hotWords rfl (by decide) (by decide)

def load6 (s : MachineState) :=
  (s.setReg .x6 ((s.getWord32 (s.getReg .x6)).zeroExtend 64)).setPC (s.pc+4)
theorem run6 (s : MachineState) (hp : s.pc = p6) (ho : accessValid (s.getReg .x6) 4 = true) :
    Steps Sign.image s 1 1 (load6 s) := by
  have h : CodeAt Sign.image p6 [0x00036303#32] := at6
  have d : fetch Sign.image s = some (.base (.LWU .x6 .x6 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .wu .x6 .x6 0) (by rfl)]
  rw [Micro.exec, show s.getReg .x6 + 0 = s.getReg .x6 from BitVec.add_zero _, LoadKind.width, if_pos ho]
  rfl
theorem j6 (s : MachineState) (hp : s.pc = p6) : (load6 s).pc = 4676#64 := by
  change s.pc + 4 = _
  rw [hp]
  rfl
abbrev p7 := 0x1244#64
def c7 := window packed 145 12
theorem at7 : CodeAt Sign.image p7 c7 :=
  codeWindow Sign.image p7 packed 3322 145 12 hotWords rfl (by decide) (by decide)
abbrev b7.res : Result :=
  let e0 := (.ld (eR .x12))
  let e1 := (bR e0 (eC 25))
  let e2 := (bN e1 (eC 15))
  let e3 := (bM e2 (eR .x27))
  let e4 := (bA (eR .x28) (eR .x6))
  let e5 := (bR e0 (eC 18))
  let e6 := (bN e5 (eC 127))
  let e7 := (bA e4 e6)
  let e8 := (bA e7 e3)
  ⟨⟨{ RegFile.init with r6 := e3, r7 := e0, r28 := e8, r29 := (eC 0xd4ce200) }, [], [.valid (mA .x12 0) 8]⟩, (.ite .ltu e8 (eC 0xd4ce200) (eC 0x12c8) (eC 0x1274)), .branch, 12, 15⟩
theorem b7 : (symRun {} c7 p7 13) = some b7.res := by rfl
theorem run7 (s : MachineState) (hp : s.pc = p7) (ho : b7.res.obligs s) :
    Steps Sign.image s 12 15 (b7.res.toState s) :=
  symRun_sound b7 at7 s hp ho
theorem j7 (s : MachineState) : (b7.res.toState s).pc = 4808#64 ∨ (b7.res.toState s).pc = 4724#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p8 := 0x1274#64
def c8 := window packed 157 4
theorem at8 : CodeAt Sign.image p8 c8 :=
  codeWindow Sign.image p8 packed 3322 157 4 hotWords rfl (by decide) (by decide)
abbrev b8.res : Result :=
  let e0 := (bS (eR .x28) (eR .x29))
  ⟨⟨{ RegFile.init with r28 := e0, r29 := (eC 0x7cec00) }, [], []⟩, (.ite .ltu e0 (eC 0x7cec00) (eC 0x12b8) (eC 0x1284)), .branch, 4, 4⟩
theorem b8 : (symRun {} c8 p8 5) = some b8.res := by rfl
theorem run8 (s : MachineState) (hp : s.pc = p8) (ho : b8.res.obligs s) :
    Steps Sign.image s 4 4 (b8.res.toState s) :=
  symRun_sound b8 at8 s hp ho
theorem j8 (s : MachineState) : (b8.res.toState s).pc = 4792#64 ∨ (b8.res.toState s).pc = 4740#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p9 := 0x1284#64
def c9 := window packed 161 4
theorem at9 : CodeAt Sign.image p9 c9 :=
  codeWindow Sign.image p9 packed 3322 161 4 hotWords rfl (by decide) (by decide)
abbrev b9.res : Result :=
  let e0 := (bS (eR .x28) (eR .x29))
  ⟨⟨{ RegFile.init with r28 := e0, r29 := (eC 0x4b12c00) }, [], []⟩, (.ite .ltu e0 (eC 0x4b12c00) (eC 0x12a8) (eC 0x1294)), .branch, 4, 4⟩
theorem b9 : (symRun {} c9 p9 5) = some b9.res := by rfl
theorem run9 (s : MachineState) (hp : s.pc = p9) (ho : b9.res.obligs s) :
    Steps Sign.image s 4 4 (b9.res.toState s) :=
  symRun_sound b9 at9 s hp ho
theorem j9 (s : MachineState) : (b9.res.toState s).pc = 4776#64 ∨ (b9.res.toState s).pc = 4756#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p10 := 0x1294#64
def c10 := window packed 165 5
theorem at10 : CodeAt Sign.image p10 c10 :=
  codeWindow Sign.image p10 packed 3322 165 5 hotWords rfl (by decide) (by decide)
abbrev b10.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (eC 0x6780), r12 := (eC 0x138), r28 := (bS (eR .x28) (eR .x29)) }, [], []⟩, (eC 0x12d8), .jump, 5, 5⟩
theorem b10 : (symRun {} c10 p10 6) = some b10.res := by rfl
theorem run10 (s : MachineState) (hp : s.pc = p10) (ho : b10.res.obligs s) :
    Steps Sign.image s 5 5 (b10.res.toState s) :=
  symRun_sound b10 at10 s hp ho
theorem j10 (s : MachineState) : (b10.res.toState s).pc = 4824#64 := rfl
abbrev p11 := 0x12a8#64
def c11 := window packed 170 4
theorem at11 : CodeAt Sign.image p11 c11 :=
  codeWindow Sign.image p11 packed 3322 170 4 hotWords rfl (by decide) (by decide)
abbrev b11.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (eC 0xc0300), r12 := (eC 0x138) }, [], []⟩, (eC 0x12d8), .jump, 4, 4⟩
theorem b11 : (symRun {} c11 p11 5) = some b11.res := by rfl
theorem run11 (s : MachineState) (hp : s.pc = p11) (ho : b11.res.obligs s) :
    Steps Sign.image s 4 4 (b11.res.toState s) :=
  symRun_sound b11 at11 s hp ho
theorem j11 (s : MachineState) : (b11.res.toState s).pc = 4824#64 := rfl
abbrev p12 := 0x12b8#64
def c12 := window packed 174 4
theorem at12 : CodeAt Sign.image p12 c12 :=
  codeWindow Sign.image p12 packed 3322 174 4 hotWords rfl (by decide) (by decide)
abbrev b12.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (eC 0x6680), r12 := (eC 0) }, [], []⟩, (eC 0x12d8), .jump, 4, 4⟩
theorem b12 : (symRun {} c12 p12 5) = some b12.res := by rfl
theorem run12 (s : MachineState) (hp : s.pc = p12) (ho : b12.res.obligs s) :
    Steps Sign.image s 4 4 (b12.res.toState s) :=
  symRun_sound b12 at12 s hp ho
theorem j12 (s : MachineState) : (b12.res.toState s).pc = 4824#64 := rfl
abbrev p13 := 0x12c8#64
def c13 := window packed 178 4
theorem at13 : CodeAt Sign.image p13 c13 :=
  codeWindow Sign.image p13 packed 3322 178 4 hotWords rfl (by decide) (by decide)
abbrev b13.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (eC 0xae9c0), r12 := (eC 0) }, [], []⟩, (eC 0x12d8), .jump, 4, 4⟩
theorem b13 : (symRun {} c13 p13 5) = some b13.res := by rfl
theorem run13 (s : MachineState) (hp : s.pc = p13) (ho : b13.res.obligs s) :
    Steps Sign.image s 4 4 (b13.res.toState s) :=
  symRun_sound b13 at13 s hp ho
theorem j13 (s : MachineState) : (b13.res.toState s).pc = 4824#64 := rfl
abbrev p14 := 0x12d8#64
def c14 := window packed 182 4
theorem at14 : CodeAt Sign.image p14 c14 :=
  codeWindow Sign.image p14 packed 3322 182 4 hotWords rfl (by decide) (by decide)
abbrev b14.res : Result :=
  let e0 := (bD (eR .x28) (eR .x6))
  let e1 := (bA (eR .x12) e0)
  let e2 := (bR e1 (eC 8))
  ⟨⟨{ RegFile.init with r6 := e2, r12 := e1 }, [], []⟩, (.ite .ne e2 (eC 0) (eC 0x12f0) (eC 0x12e8)), .branch, 4, 7⟩
theorem b14 : (symRun {} c14 p14 5) = some b14.res := by rfl
theorem run14 (s : MachineState) (hp : s.pc = p14) (ho : b14.res.obligs s) :
    Steps Sign.image s 4 7 (b14.res.toState s) :=
  symRun_sound b14 at14 s hp ho
theorem j14 (s : MachineState) : (b14.res.toState s).pc = 4848#64 ∨ (b14.res.toState s).pc = 4840#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p15 := 0x12e8#64
def c15 := window packed 186 1
theorem at15 : CodeAt Sign.image p15 c15 :=
  codeWindow Sign.image p15 packed 3322 186 1 hotWords rfl (by decide) (by decide)
abbrev b15.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (eR .x11) (eR .x23) (eC 0x1344) (eC 0x12ec)), .branch, 1, 1⟩
theorem b15 : (symRun {} c15 p15 2) = some b15.res := by rfl
theorem run15 (s : MachineState) (hp : s.pc = p15) (ho : b15.res.obligs s) :
    Steps Sign.image s 1 1 (b15.res.toState s) :=
  symRun_sound b15 at15 s hp ho
theorem j15 (s : MachineState) : (b15.res.toState s).pc = 4932#64 ∨ (b15.res.toState s).pc = 4844#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p16 := 0x12ec#64
def c16 := window packed 187 1
theorem at16 : CodeAt Sign.image p16 c16 :=
  codeWindow Sign.image p16 packed 3322 187 1 hotWords rfl (by decide) (by decide)
abbrev b16.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (eC 0x12f4), .jump, 1, 1⟩
theorem b16 : (symRun {} c16 p16 2) = some b16.res := by rfl
theorem run16 (s : MachineState) (hp : s.pc = p16) (ho : b16.res.obligs s) :
    Steps Sign.image s 1 1 (b16.res.toState s) :=
  symRun_sound b16 at16 s hp ho
theorem j16 (s : MachineState) : (b16.res.toState s).pc = 4852#64 := rfl
abbrev p17 := 0x12f0#64
def c17 := window packed 188 1
theorem at17 : CodeAt Sign.image p17 c17 :=
  codeWindow Sign.image p17 packed 3322 188 1 hotWords rfl (by decide) (by decide)
abbrev b17.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (eR .x11) (eR .x22) (eC 0x1344) (eC 0x12f4)), .branch, 1, 1⟩
theorem b17 : (symRun {} c17 p17 2) = some b17.res := by rfl
theorem run17 (s : MachineState) (hp : s.pc = p17) (ho : b17.res.obligs s) :
    Steps Sign.image s 1 1 (b17.res.toState s) :=
  symRun_sound b17 at17 s hp ho
theorem j17 (s : MachineState) : (b17.res.toState s).pc = 4932#64 ∨ (b17.res.toState s).pc = 4852#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p18 := 0x12f4#64
def c18 := window packed 189 8
theorem at18 : CodeAt Sign.image p18 c18 :=
  codeWindow Sign.image p18 packed 3322 189 8 hotWords rfl (by decide) (by decide)
abbrev b18.res : Result :=
  let e0 := (bR (eR .x12) (eC 6))
  let e1 := (bL e0 (eC 3))
  let e2 := (bA e1 (eC 0x60000))
  let e3 := (.ld e2)
  let e4 := (bR e3 (eR .x12))
  let e5 := (bN e4 (eC 1))
  ⟨⟨{ RegFile.init with r6 := e5, r28 := (eC 0x60000) }, [], [.valid ⟨(some e1), 0x60000#64⟩ 8]⟩, (.ite .ne e5 (eC 0) (eC 0x1344) (eC 0x1314)), .branch, 8, 8⟩
theorem b18 : (symRun {} c18 p18 9) = some b18.res := by rfl
theorem run18 (s : MachineState) (hp : s.pc = p18) (ho : b18.res.obligs s) :
    Steps Sign.image s 8 8 (b18.res.toState s) :=
  symRun_sound b18 at18 s hp ho
theorem j18 (s : MachineState) : (b18.res.toState s).pc = 4932#64 ∨ (b18.res.toState s).pc = 4884#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p19 := 0x1314#64
def c19 := window packed 197 12
theorem at19 : CodeAt Sign.image p19 c19 :=
  codeWindow Sign.image p19 packed 3322 197 12 hotWords rfl (by decide) (by decide)
abbrev b19.res : Result :=
  let e0 := (bL (eR .x12) (eC 9))
  let e1 := (bR (eR .x7) (eC 9))
  let e2 := (bN e1 (eC 0x1ff))
  let e3 := (bO e0 e2)
  let e4 := (bR e3 (eC 6))
  let e5 := (bL e4 (eC 3))
  let e6 := (bA e5 (eC 0x61000))
  let e7 := (.ld e6)
  let e8 := (bR e7 e3)
  let e9 := (bN e8 (eC 1))
  ⟨⟨{ RegFile.init with r6 := e9, r7 := (eC 0x61000), r29 := e3 }, [], [.valid ⟨(some e5), 0x61000#64⟩ 8]⟩, (.ite .eq e9 (eC 0) (eC 0x1354) (eC 0x1344)), .branch, 12, 12⟩
theorem b19 : (symRun {} c19 p19 13) = some b19.res := by rfl
theorem run19 (s : MachineState) (hp : s.pc = p19) (ho : b19.res.obligs s) :
    Steps Sign.image s 12 12 (b19.res.toState s) :=
  symRun_sound b19 at19 s hp ho
theorem j19 (s : MachineState) : (b19.res.toState s).pc = 4948#64 ∨ (b19.res.toState s).pc = 4932#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p20 := 0x1344#64
def c20 := window packed 209 2
theorem at20 : CodeAt Sign.image p20 c20 :=
  codeWindow Sign.image p20 packed 3322 209 2 hotWords rfl (by decide) (by decide)
abbrev b20.res : Result :=
  let e0 := (bA (eR .x18) (eC 1))
  ⟨⟨{ RegFile.init with r18 := e0 }, [], []⟩, (.ite .ltu e0 (eR .x19) (eC 0x11b8) (eC 0x134c)), .branch, 2, 2⟩
theorem b20 : (symRun {} c20 p20 3) = some b20.res := by rfl
theorem run20 (s : MachineState) (hp : s.pc = p20) (ho : b20.res.obligs s) :
    Steps Sign.image s 2 2 (b20.res.toState s) :=
  symRun_sound b20 at20 s hp ho
theorem j20 (s : MachineState) : (b20.res.toState s).pc = 4536#64 ∨ (b20.res.toState s).pc = 4940#64 := by
  rw [Result.toState_pc]
  exact choose s _ _ _ _ _
abbrev p21 := 0x134c#64
def c21 := window packed 211 1
theorem at21 : CodeAt Sign.image p21 c21 :=
  codeWindow Sign.image p21 packed 3322 211 1 hotWords rfl (by decide) (by decide)
abbrev b21.res : Result :=
  ⟨⟨RegFile.init, [], []⟩, (eC 0x1350), .jump, 1, 1⟩
theorem b21 : (symRun {} c21 p21 2) = some b21.res := by rfl
theorem run21 (s : MachineState) (hp : s.pc = p21) (ho : b21.res.obligs s) :
    Steps Sign.image s 1 1 (b21.res.toState s) :=
  symRun_sound b21 at21 s hp ho
theorem j21 (s : MachineState) : (b21.res.toState s).pc = 4944#64 := rfl
#print axioms run0
#print axioms run5
#print axioms choose
#print axioms at0
#print axioms call0
#print axioms at1
#print axioms run1
#print axioms j1
#print axioms at2
#print axioms run2
#print axioms j2
#print axioms at3
#print axioms run3
#print axioms j3
#print axioms at4
#print axioms run4
#print axioms j4
#print axioms at5
#print axioms j5
#print axioms at6
#print axioms run6
#print axioms j6
#print axioms at7
#print axioms run7
#print axioms j7
#print axioms at8
#print axioms run8
#print axioms j8
#print axioms at9
#print axioms run9
#print axioms j9
#print axioms at10
#print axioms run10
#print axioms j10
#print axioms at11
#print axioms run11
#print axioms j11
#print axioms at12
#print axioms run12
#print axioms j12
#print axioms at13
#print axioms run13
#print axioms j13
#print axioms at14
#print axioms run14
#print axioms j14
#print axioms at15
#print axioms run15
#print axioms j15
#print axioms at16
#print axioms run16
#print axioms j16
#print axioms at17
#print axioms run17
#print axioms j17
#print axioms at18
#print axioms run18
#print axioms j18
#print axioms at19
#print axioms run19
#print axioms j19
#print axioms at20
#print axioms run20
#print axioms j20
#print axioms at21
#print axioms run21
#print axioms j21
end Alias29.Images.Hot
