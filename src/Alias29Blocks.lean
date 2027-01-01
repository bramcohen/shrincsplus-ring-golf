import Mathlib.Tactic.Eval
import Alias29Fetch
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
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
shrincs_block b0 := symRun {} c0 p0 13
theorem run0 (s : MachineState) (hp : s.pc = p0) (ho : b0.res.obligs s) :
    Steps Sign.image s 11 11 (b0.res.toState s) :=
  symRun_sound b0 at0 s hp ho
theorem call0 (s : MachineState) (ho : b0.res.obligs s) : fetch Sign.image (b0.res.toState s) = some (.base .ECALL) := symRun_ecall b0 at0 s ho rfl
abbrev p1 := 0x11e8#64
def c1 := window packed 122 3
theorem at1 : CodeAt Sign.image p1 c1 :=
  codeWindow Sign.image p1 packed 3322 122 3 hotWords rfl (by decide) (by decide)
shrincs_block b1 := symRun {} c1 p1 4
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
shrincs_block b2 := symRun {} c2 p2 4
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
shrincs_block b3 := symRun {} c3 p3 4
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
shrincs_block b4 := symRun {} c4 p4 6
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
shrincs_block b5 := symRun {} c5 p5 9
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
shrincs_block b7 := symRun {} c7 p7 13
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
shrincs_block b8 := symRun {} c8 p8 5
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
shrincs_block b9 := symRun {} c9 p9 5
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
shrincs_block b10 := symRun {} c10 p10 6
theorem run10 (s : MachineState) (hp : s.pc = p10) (ho : b10.res.obligs s) :
    Steps Sign.image s 5 5 (b10.res.toState s) :=
  symRun_sound b10 at10 s hp ho
theorem j10 (s : MachineState) : (b10.res.toState s).pc = 4824#64 := rfl
abbrev p11 := 0x12a8#64
def c11 := window packed 170 4
theorem at11 : CodeAt Sign.image p11 c11 :=
  codeWindow Sign.image p11 packed 3322 170 4 hotWords rfl (by decide) (by decide)
shrincs_block b11 := symRun {} c11 p11 5
theorem run11 (s : MachineState) (hp : s.pc = p11) (ho : b11.res.obligs s) :
    Steps Sign.image s 4 4 (b11.res.toState s) :=
  symRun_sound b11 at11 s hp ho
theorem j11 (s : MachineState) : (b11.res.toState s).pc = 4824#64 := rfl
abbrev p12 := 0x12b8#64
def c12 := window packed 174 4
theorem at12 : CodeAt Sign.image p12 c12 :=
  codeWindow Sign.image p12 packed 3322 174 4 hotWords rfl (by decide) (by decide)
shrincs_block b12 := symRun {} c12 p12 5
theorem run12 (s : MachineState) (hp : s.pc = p12) (ho : b12.res.obligs s) :
    Steps Sign.image s 4 4 (b12.res.toState s) :=
  symRun_sound b12 at12 s hp ho
theorem j12 (s : MachineState) : (b12.res.toState s).pc = 4824#64 := rfl
abbrev p13 := 0x12c8#64
def c13 := window packed 178 4
theorem at13 : CodeAt Sign.image p13 c13 :=
  codeWindow Sign.image p13 packed 3322 178 4 hotWords rfl (by decide) (by decide)
shrincs_block b13 := symRun {} c13 p13 5
theorem run13 (s : MachineState) (hp : s.pc = p13) (ho : b13.res.obligs s) :
    Steps Sign.image s 4 4 (b13.res.toState s) :=
  symRun_sound b13 at13 s hp ho
theorem j13 (s : MachineState) : (b13.res.toState s).pc = 4824#64 := rfl
abbrev p14 := 0x12d8#64
def c14 := window packed 182 4
theorem at14 : CodeAt Sign.image p14 c14 :=
  codeWindow Sign.image p14 packed 3322 182 4 hotWords rfl (by decide) (by decide)
shrincs_block b14 := symRun {} c14 p14 5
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
shrincs_block b15 := symRun {} c15 p15 2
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
shrincs_block b16 := symRun {} c16 p16 2
theorem run16 (s : MachineState) (hp : s.pc = p16) (ho : b16.res.obligs s) :
    Steps Sign.image s 1 1 (b16.res.toState s) :=
  symRun_sound b16 at16 s hp ho
theorem j16 (s : MachineState) : (b16.res.toState s).pc = 4852#64 := rfl
abbrev p17 := 0x12f0#64
def c17 := window packed 188 1
theorem at17 : CodeAt Sign.image p17 c17 :=
  codeWindow Sign.image p17 packed 3322 188 1 hotWords rfl (by decide) (by decide)
shrincs_block b17 := symRun {} c17 p17 2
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
shrincs_block b18 := symRun {} c18 p18 9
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
shrincs_block b19 := symRun {} c19 p19 13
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
shrincs_block b20 := symRun {} c20 p20 3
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
shrincs_block b21 := symRun {} c21 p21 2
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
