import Alias29SymIrAbbrev
import Alias29StartBase
import Alias29RvPath

/-! Relocatable RV64 reference for the candidate quotient gate.
x12 still points at the HASH output. x18 through x23 hold the two
divisors, two quotient bounds, combined cutoff and mark radix. -/
namespace Alias29.U2752.DigestGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.SymIr
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def code : List (BitVec 32) :=
  [0x00063303, 0x00863383, 0x01063503, 0x01863583, -- LD x6,x7,x10,x11
   0x00e3d393, 0x00255513, 0x0015d593,             -- SRLI by 14,2,1
   0x0323d6b3, 0x03355733, 0x0335d7b3,             -- DIVU x13,x14,x15
   0x01473833, 0x0157b8b3, 0x01187833,             -- SLTU, SLTU, AND
   0x035686b3, 0x00f686b3,                         -- MUL, ADD into x13
   0x0166b8b3, 0x01187833,                         -- SLTU, AND into x16
   0x0376d7b3, 0x0376f8b3]                         -- DIVU x15, REMU x17

abbrev gate.res : Result :=
  let e0 := (bA (eR .x12) (eC 8))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 14))
  let e3 := (bA (eR .x12) (eC 16))
  let e4 := (.ld e3)
  let e5 := (bR e4 (eC 2))
  let e6 := (bA (eR .x12) (eC 24))
  let e7 := (.ld e6)
  let e8 := (bR e7 (eC 1))
  let e9 := (bD e2 (eR .x18))
  let e10 := (bM e9 (eR .x21))
  let e11 := (bD e8 (eR .x19))
  let e12 := (bA e10 e11)
  let e13 := (bD e5 (eR .x19))
  ⟨⟨{ RegFile.init with r6 := (.ld (eR .x12)), r7 := e2, r10 := e5, r11 := e8, r13 := e12, r14 := e13, r15 := (bD e12 (eR .x23)), r16 := (bN (bN (bU e13 (eR .x20)) (bU e11 (eR .x21))) (bU e12 (eR .x22))), r17 := (bE e12 (eR .x23)) }, [], [.valid (mA .x12 24) 8, .valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x104c), .fuel, 19, 37⟩
theorem gate : (symRun {} code 0x1000#64 19) = some gate.res := by rfl

def result (s : MachineState) := gate.res.st.toState s (s.pc + 76#64)
def clobbered : List Reg := [.x6,.x7,.x10,.x11,.x13,.x14,.x15,.x16,.x17]

structure Constants (s : MachineState) : Prop where
  base : s.getReg .x18 = 87300939375
  p : s.getReg .x19 = 274941996890625
  mid : s.getReg .x20 = 16773
  top : s.getReg .x21 = 33546
  limit : s.getReg .x22 = 432605499
  radix : s.getReg .x23 = 75723

theorem steps {im : Image} {s : MachineState} (hc : CodeAt im s.pc code)
    (dst : s.getReg .x12 = 4160) : Steps im s 19 37 (result s) := by
  have ok : gate.res.obligs s := by
    simp only [Result.obligs, gate.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, dst]
    decide
  have run := symRun_reloc gate rfl hc s rfl ok
  have pc : gate.res.pc.eval s + (s.pc - 0x1000#64) = s.pc + 76 := by
    change (0x1000#64 + 76#64) + (s.pc - 0x1000#64) = _
    rw [BitVec.add_comm, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rfl
  rw [pc] at run
  exact run

theorem regs (s : MachineState) : RegsPreserved clobbered s (result s) :=
  SymState.regsPreserved (st := gate.res.st) (by decide) s _

theorem mem (s : MachineState) (a : Word) : (result s).getMem a = s.getMem a :=
  SymState.memEq_of_nil (st := gate.res.st) rfl s _ a

#print axioms gate
#print axioms steps
#print axioms regs
#print axioms mem
end Alias29.U2752.DigestGate
