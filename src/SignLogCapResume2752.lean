import SignLogCapLimit2752
import SignLogCapSlots2752

/-! See docs/reduction/SignLogCapResume2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan (exitCode restoreCode restored)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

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

#print axioms AfterWrite.finish
#print axioms call_steps
#print axioms resume_steps
#print axioms retry_cut
end Alias29.U2752.LogCap
