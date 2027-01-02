import VerifierPositionCode
import VerifierPositionWords

/-! Follow the verifier's actual BNE at 4368. A zero flag halts with
exit code one. Otherwise, save the mark and form the rectangle index. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 450000
open Uniform2752.Digest (good)

variable {s : MachineState} {a : BitVec 256}

private theorem gate (pc : s.pc = 4368) (out : DigestGate.Parsed a s) :
    Steps image s 1 1 (s.setPC (if good a then 4384 else 4372)) := by
  have op : fetch image s = some (.base (.BNE .x16 .x0 16#13)) :=
    (CodeAt.fetch (partAt 0 1 (by decide)) s pc).trans rfl
  refine Steps.step op ?_ (Steps.refl _)
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
    out.valid, pc, show s.getReg .x0 = 0 from rfl]
  by_cases g : good a
  · simp only [if_pos g]
    rfl
  · simp only [if_neg g]
    rfl

structure Rejected (s t : MachineState) : Prop where
  steps : Steps image s 3 3 t
  pc : t.pc = 4380
  halt : fetch image t = some (.base .ECALL)
  mode : t.getReg .x5 = 1
  status : t.getReg .x10 = 1
  regs : RegsPreserved [.x5,.x10] s t
  mem : ∀ p, t.getMem p = s.getMem p

theorem stop (pc : s.pc = 4368) (out : DigestGate.Parsed a s) (g : ¬good a) :
    ∃ t, Rejected s t := by
  have head := gate pc out
  rw [if_neg g] at head
  let u := s.setPC 4372
  have tail := symRun_sound deny (partAt 1 3 (by decide)) u rfl trivial
  exact ⟨_, head.trans tail, rfl, symRun_ecall deny (partAt 1 3 (by decide)) u trivial rfl,
    rfl, rfl, SymState.regsPreserved (st := deny.res.st) (by decide) u _,
    SymState.memEq_of_nil (st := deny.res.st) rfl u _⟩

def writes : List Reg := [.x5,.x6,.x7,.x8,.x9,.x10,.x12,.x13,.x16]

structure Indexed (s t : MachineState) (a : BitVec 256) : Prop where
  steps : Steps image s 28 46 t
  pc : t.pc = 4492
  base : t.getReg .x5 = 4096
  ix : (t.getReg .x9).toNat = indexOf a
  digit : t.getReg .x13 = (s.getReg .x6 >>> 9) &&& 511#64
  regs : RegsPreserved writes s t
  mem : ∀ p, t.getMem p = if p = 4384 then s.getReg .x17 else s.getMem p

theorem proceed (pc : s.pc = 4368) (out : DigestGate.Parsed a s) (g : good a) :
    ∃ t, Indexed s t a := by
  have head := gate pc out
  rw [if_pos g] at head
  let u := s.setPC 4384
  have tail := symRun_sound prepare (partAt 4 27 (by decide)) u rfl trivial
  refine ⟨_, head.trans tail, rfl, rfl, ?_, rfl,
    SymState.regsPreserved (st := prepare.res.st) (by decide) u _, ?_⟩
  · exact parsed (s := s) out
  · intro p
    rfl

end Alias29.U2752.Verifier.Locate
