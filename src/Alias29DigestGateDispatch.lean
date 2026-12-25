import Alias29DigestGateInit
import Uniform2752DigestCensus

/-! The final two comparisons. Fall through on a matching packet and
skip one instruction on either rejection. Computing the expected mark
and excluding positions from the failure history are separate steps. -/
namespace Alias29.U2752.DigestGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Mark good pick)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

def test : List (BitVec 32) := [0x00080663, 0x01889463]
def ticks (a : BitVec 256) := if good a then 2 else 1
def nextPC (pc : Word) (mark : Mark) (a : BitVec 256) :=
  if (pick mark a).isSome then pc + 8 else pc + 12

def Target (mark : Mark) (a : BitVec 256) (s : MachineState) : Prop :=
  ∀ h : good a, (s.getReg .x24).toNat = (mark (Uniform2752.Digest.layout ⟨a,h⟩).1).val

variable {im : Image} {s u : MachineState} {mark : Mark} {a : BitVec 256}

/-- A caller can compute the target between the gate and these
branches. Only the flag and token must survive that computation. -/
theorem dispatch (here : CodeAt im s.pc test) (out : Parsed a u)
    (flag : s.getReg .x16 = u.getReg .x16) (token : s.getReg .x17 = u.getReg .x17)
    (target : Target mark a s) :
    Steps im s (ticks a) (ticks a) (s.setPC (nextPC s.pc mark a)) := by
  have first : fetch im s = some (.base (.BEQ .x16 .x0 12#13)) :=
    (CodeAt.fetch_at here 0 _ rfl s (by rw [Nat.mul_zero, BitVec.add_zero])).trans rfl
  by_cases h : good a
  · let t := s.setPC (s.pc + 4)
    have start : ordinaryStep s (.base (.BEQ .x16 .x0 12#13)) = some t := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, flag, out.valid, h,
        if_true, show s.getReg .x0 = 0 by rfl]
      rfl
    have second : fetch im t = some (.base (.BNE .x17 .x24 8#13)) :=
      (CodeAt.fetch_at here 1 _ rfl t rfl).trans rfl
    let packet := Uniform2752.Digest.layout ⟨a,h⟩
    have eq : t.getReg .x17 = t.getReg .x24 ↔ packet.2 = mark packet.1 := by
      rw [show t.getReg .x17 = _ from token, show t.getReg .x24 = s.getReg .x24 by rfl,
        ← BitVec.toNat_inj, (out.packet h).1, target h]
      exact Fin.ext_iff.symm
    have last : ordinaryStep t (.base (.BNE .x17 .x24 8#13)) =
        some (s.setPC (nextPC s.pc mark a)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, bne_iff_ne,
        ne_eq, eq, nextPC, pick, dif_pos h]
      by_cases e : packet.2 = mark packet.1
      · rw [if_neg (not_not.mpr e), if_pos e, show t.pc = s.pc + 4 by rfl, BitVec.add_assoc]
        rfl
      · rw [if_pos e, if_neg e, show t.pc = s.pc + 4 by rfl, BitVec.add_assoc]
        rfl
    rw [ticks, if_pos h]
    exact Steps.step first start (Steps.step second last (Steps.refl _))
  · have bad : ordinaryStep s (.base (.BEQ .x16 .x0 12#13)) =
        some (s.setPC (nextPC s.pc mark a)) := by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, flag, out.valid, h,
        if_false, show s.getReg .x0 = 0 by rfl, nextPC, pick]
      rfl
    rw [ticks, if_neg h]
    exact Steps.step first bad (Steps.refl _)

/-- Contiguous reference path when the expected mark is already in x24.
It costs 55 cycles on a failed quotient test and 56 otherwise. -/
theorem checked (here : CodeAt im s.pc (block ++ test)) (dst : s.getReg .x12 = 4160)
    (data : readBuffer s 4160 32 = a) (target : Target mark a s) :
    Steps im s (36 + ticks a) (54 + ticks a)
      ((finish s).setPC (nextPC (s.pc + 144) mark a)) ∧ Parsed a (finish s) := by
  have pre : CodeAt im s.pc block := by
    have sub := CodeAt.sub here 0 36 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at sub
    exact sub
  obtain ⟨run, pc, out, _, keep, _⟩ := full pre dst data
  have tail : CodeAt im (finish s).pc test := by
    rw [pc]
    exact CodeAt.sub here 36 2 (by decide)
  have aim : Target mark a (finish s) := by
    intro h
    rw [keep .x24 (by decide)]
    exact target h
  have go := dispatch tail out rfl rfl aim
  rw [pc] at go
  exact ⟨run.trans go, out⟩

#print axioms dispatch
#print axioms checked
end Alias29.U2752.DigestGate
