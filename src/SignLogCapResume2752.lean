import VerificationFixedHash
import SignReject
import SignLogCapGuard2752

namespace Alias29.U2752.LogCap
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan (exitCode restoreCode restored)
def beforeCode : List (BitVec 32) := [0x01013403,0x01813483,0x00013c83,0x1fd021ef]
def suffixCode : List (BitVec 32) :=
  [0x00ff61b7,0x00001237,0x49120213,0x01d00d93,0x00668fb7,0x000012b7,
   0x00300313,0x0062b023,0x03003303,0x0062bc23,0x03803303,0x0262b023,
   0x04003303,0x0262b423,0x04803303,0x0262b823,0x0202bc23]

def front : Result := (symRun {} beforeCode 0x11cc 3).get (by decide)
def suffix : Result := (symRun {} suffixCode 0x11dc 17).get (by decide)

theorem front_run : symRun {} beforeCode 0x11cc 3 = some front := (Option.some_get _).symm
theorem suffix_run : symRun {} suffixCode 0x11dc 17 = some suffix := (Option.some_get _).symm

structure Windows (im : Image) : Prop where
  exit : CodeAt im 0x1360 exitCode
  back : CodeAt im 0x1220 restoreCode
  slots : CodeAt im 0x1450 retryCode
  before : CodeAt im 0x11cc beforeCode
  work : CodeAt im 0x3bd4 helperCode
  afterCall : CodeAt im 0x11dc suffixCode

def called (s : MachineState) := ((front.toState s).setReg .x3 0x11dc).setPC 0x3bd4
def resumed (s : MachineState) := suffix.toState (returned (called s))
def reenter (s : MachineState) := (restored (resumed (atResume s))).setPC 0x1238

variable {im : Image} {s : MachineState} {i j : ℕ}

theorem call_steps (w : Windows im) (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0) :
    Steps im s 4 4 (called s) := by
  have ok : front.obligs s := by
    change accessValid (s.getReg .x2 + 0) 8 = true ∧
      accessValid (s.getReg .x2 + 24) 8 = true ∧ accessValid (s.getReg .x2 + 16) 8 = true
    rw [base]
    decide
  let v := front.toState s
  have run : Steps im s 3 3 v := symRun_sound front_run w.before s pc ok
  have op : fetch im v = some (.base (.JAL .x3 0x29fc)) :=
    (CodeAt.fetch_at w.before 3 _ rfl v rfl).trans rfl
  exact run.trans (.step op rfl (.refl _))

theorem resume_steps (w : Windows im) (pc : s.pc = 0x11cc) (base : s.getReg .x2 = 0x18d0)
    (hi : i ≤ 2^25) (hj : j < 15)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 i) (paid : (s.getMem 0x18d8).toNat = j) :
    Steps im s 33 33 ((restored (resumed s)).setPC (guardPC i j)) := by
  have pre := call_steps w pc base
  have work := helper_steps w.work (s := called s) rfl base rfl
  have post : Steps im (returned (called s)) 17 17 (resumed s) :=
    symRun_sound suffix_run w.afterCall _ rfl True.intro
  have counter : (resumed s).getReg .x25 = BitVec.ofNat 64 i := by
    change s.getMem (s.getReg .x2) = _
    rw [base,ix]
  have lim : (resumed s).getReg .x26 = limit j :=
    returned_limit (s := called s) base paid hj
  exact ((pre.trans work).trans post).trans (restore_steps w.exit w.back rfl hi hj counter lim)

theorem retry_cut (w : Windows im) {ready : Index} (h : Hash)
    (pc : s.pc = 0x1450) (base : s.getReg .x2 = 0x18d0) (hi : i ≤ 2^25)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 i) (paid : (s.getMem 0x18d8).toNat = j)
    (ok : Active i j → ready i j (reenter s)) :
    FixedSegment im h (Cut ready i j) s 0 37 := by
  by_cases more : j < 15
  · have first := slot_more w.slots pc base (by rw [paid]; exact more)
    have run := first.trans (resume_steps w rfl base hi more ix paid)
    exact .steps run (.next (guard_cut (s := restored (resumed (atResume s))) ok))
  · have last : (retryTarget s).pc = 0x136c := if_neg (by omega)
    have off : ¬ Active i j := fun a => more a.1
    have stop : FixedSegment im h (Cut ready i j) s 0 3 :=
      .steps (slot_steps w.slots pc base) (.next (.inr ⟨off,last⟩))
    exact stop.weaken le_rfl (by decide)

structure AfterWrite (ready : Index) (i j : ℕ) (s : MachineState) : Prop where
  pc : s.pc = 0x1450
  base : s.getReg .x2 = 0x18d0
  hi : i ≤ 2^25
  ix : s.getMem 0x18d0 = BitVec.ofNat 64 i
  paid : (s.getMem 0x18d8).toNat = j
  ok : Active i j → ready i j (reenter s)

theorem AfterWrite.finish {ready : Index} (a : AfterWrite ready i j s)
    (w : Windows im) (h : Hash) : FixedSegment im h (Cut ready i j) s 0 37 :=
  retry_cut w h a.pc a.base a.hi a.ix a.paid a.ok
end

end Alias29.U2752.LogCap
