import VerificationFixedHash
import SignReject

/-! See docs/reduction/SignLogCapSlots2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def retryCode : List (BitVec 32) := [0x00813303,0x00f00393,0xf0737ae3,0xd71ff06f]

def slots : Result := (symRun {} retryCode 0x1450 2).get (by decide)

theorem slots_run : symRun {} retryCode 0x1450 2 = some slots := (Option.some_get _).symm

def loadedPaid (s : MachineState) := slots.toState s

variable {s : MachineState} {im : Image}

def retryTarget (s : MachineState) :=
  (loadedPaid s).setPC (if (s.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c)

theorem slot_steps (code : CodeAt im 0x1450 retryCode) (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (retryTarget s) := by
  have ok : slots.obligs s := by
    change accessValid (s.getReg .x2 + 8) 8 = true
    rw [state]; decide
  have run : Steps im s 2 2 (loadedPaid s) := symRun_sound slots_run code s pc ok
  let v := loadedPaid s
  have vp : v.pc = 0x1458 := rfl
  have op : fetch im v = some (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) :=
    (CodeAt.fetch_at code 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x6).ult (v.getReg .x7) = true ↔ (s.getMem 0x18d8).toNat < 15 := by
    change (s.getMem (s.getReg .x2 + 8)).ult 15 = true ↔ _
    rw [state, BitVec.ult, decide_eq_true_eq]
    rfl
  have step : ordinaryStep v (.base (.BGEU .x6 .x7 (BitVec.ofInt 13 (-236)))) =
      some (retryTarget s) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp, retryTarget]
    by_cases more : (s.getMem 0x18d8).toNat < 15
    · rw [if_neg (not_not.mpr more), if_pos more]; rfl
    · rw [if_pos more, if_neg more]; rfl
  exact run.trans (.step op step (.refl _))

def atResume (s : MachineState) := (loadedPaid s).setPC 0x11cc

theorem slot_more (code : CodeAt im 0x1450 retryCode) (pc : s.pc = 0x1450) (state : s.getReg .x2 = 0x18d0)
    (more : (s.getMem 0x18d8).toNat < 15) :
    Steps im s 4 4 (atResume s) := by
  let t := retryTarget s
  have tp : t.pc = 0x145c := if_pos more
  have jump : fetch im t = some (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) :=
    (CodeAt.fetch_at code 3 _ rfl t tp).trans rfl
  have step : ordinaryStep t (.base (.JAL .x0 (BitVec.ofInt 21 (-656)))) =
      some (t.setPC (t.pc + signExtend21 (BitVec.ofInt 21 (-656)))) := rfl
  rw [tp] at step
  exact (slot_steps code pc state).trans (.step jump step (.refl _))

#print axioms slot_steps
#print axioms slot_more
end Alias29.U2752.LogCap
