import Alias29StartBase
import Alias29RvPath

/-! Relocatable RV64 reference for the candidate quotient gate.
x12 still points at the HASH output. x18 through x23 hold the two
divisors, two quotient bounds, combined cutoff and mark radix. -/
namespace Alias29.U2752.DigestGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open S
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
  let e0 := (zA (zR .x12) (zC 8))
  let e1 := (.ld e0)
  let e2 := (zG e1 (zC 14))
  let e3 := (zA (zR .x12) (zC 16))
  let e4 := (.ld e3)
  let e5 := (zG e4 (zC 2))
  let e6 := (zA (zR .x12) (zC 24))
  let e7 := (.ld e6)
  let e8 := (zG e7 (zC 1))
  let e9 := (.bin .divu e2 (zR .x18))
  let e10 := (zU e9 (zR .x21))
  let e11 := (.bin .divu e8 (zR .x19))
  let e12 := (zA e10 e11)
  let e13 := (.bin .divu e5 (zR .x19))
  ⟨⟨{ RegFile.init with r6 := (.ld (zR .x12)), r7 := e2, r10 := e5, r11 := e8, r13 := e12, r14 := e13, r15 := (.bin .divu e12 (zR .x23)), r16 := (zN (zN (zT e13 (zR .x20)) (zT e11 (zR .x21))) (zT e12 (zR .x22))), r17 := (.bin .remu e12 (zR .x23)) }, [], [zV .x12 24, zV .x12 16, zV .x12 8, zV .x12 0]⟩, (zC 0x104c), .fuel, 19, 37⟩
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
