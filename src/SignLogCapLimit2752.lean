import SignLogCapGuard2752

/-! See docs/reduction/SignLogCapLimit2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

def helperCode : List (BitVec 32) := [0x00816203,0x02000d37,0x01521213,0x404d0d33,0x00018067]
def helper : Result := (symRun {} (helperCode.drop 1) 0x3bd8 3).get (by decide)

theorem helper_run : symRun {} (helperCode.drop 1) 0x3bd8 3 = some helper := (Option.some_get _).symm

def countLoaded (s : MachineState) :=
  (s.setReg .x4 ((s.getWord32 (s.getReg .x2 + 8)).zeroExtend 64)).setPC 0x3bd8

def returned (s : MachineState) := (helper.toState (countLoaded s)).setPC 0x11dc

variable {im : Image} {s : MachineState} {j : ℕ}

theorem helper_steps (code : CodeAt im 0x3bd4 helperCode) (pc : s.pc = 0x3bd4)
    (base : s.getReg .x2 = 0x18d0) (link : s.getReg .x3 = 0x11dc) :
    Steps im s 5 5 (returned s) := by
  have ok : accessValid (s.getReg .x2 + 8) 4 = true := by rw [base]; decide
  have load : fetch im s = some (.base (.LWU .x4 .x2 8)) :=
    (CodeAt.fetch_at code 0 _ rfl s pc).trans rfl
  have stepOne : ordinaryStep s (.base (.LWU .x4 .x2 8)) = some (countLoaded s) := by
    rw [classify_sound (m := .load .wu .x4 .x2 8) rfl, Micro.exec, LoadKind.width, if_pos ok,pc]
    rfl
  have rest : CodeAt im 0x3bd8 (helperCode.drop 1) := CodeAt.sub code 1 4 (by decide)
  let v := helper.toState (countLoaded s)
  have tail : Steps im (countLoaded s) 3 3 v := symRun_sound helper_run rest _ rfl True.intro
  have run : Steps im s 4 4 v := .step load stepOne tail
  have op : fetch im v = some (.base (.JALR .x0 .x3 0)) :=
    (CodeAt.fetch_at code 4 _ rfl v rfl).trans rfl
  have step : ordinaryStep v (.base (.JALR .x0 .x3 0)) = some (returned s) := by
    rw [classify_sound (m := .jalr .x0 .x3 0#64) rfl, Micro.exec, BitVec.add_zero,
      show v.getReg .x3 = 0x11dc from link]
    rfl
  exact run.trans (.step op step (.refl _))

theorem paid_low (paid : (s.getMem 0x18d8).toNat = j) (hj : j < 15) :
    ((s.getWord32 0x18d8).zeroExtend 64).toNat = j := by
  change (((s.getMem 0x18d8).extractLsb' 0 32).zeroExtend 64).toNat = j
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,paid]
  omega

theorem returned_limit (base : s.getReg .x2 = 0x18d0)
    (paid : (s.getMem 0x18d8).toNat = j) (hj : j < 15) :
    (returned s).getReg .x26 = limit j := by
  change (33554432 : Word) - ((s.getWord32 (s.getReg .x2 + 8)).zeroExtend 64 <<< (21 : ℕ)) = _
  rw [base,show (0x18d0 : Word) + 8 = 0x18d8 from rfl]
  have shifted : ((s.getWord32 0x18d8).zeroExtend 64 <<< (21 : ℕ)).toNat = 2^21*j := by
    rw [BitVec.toNat_shiftLeft,paid_low paid hj,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,shifted,show (33554432 : Word).toNat = 33554432 from rfl]; omega),shifted,limit,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2^25 - 2^21*j < 2^64)]
  rfl

#print axioms helper_steps
#print axioms paid_low
#print axioms returned_limit
end Alias29.U2752.LogCap
