import SymIrAbbrev2752
import CoverageWords
import Alias29StartBase

/-!
Reference verifier coverage routine. x10 points at spread, required and
the nine adjusted bias words. x11 points at nine zero-extended digits.
x12 returns one for full coverage and zero otherwise. No stack or calls.
-/

namespace Alias29.U2752.VerifyCoverage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen Uniform2752.CountScreen.Coverage
set_option autoImplicit false
set_option maxRecDepth 5500

/-- Prepay 10 copies of the spread constant in the table, then add
the negative part of (x - 10) times spread, modulo 2^64. -/
def adjusted (l : Nat) (i : Fin 9) := bias l i + 10#64 * spread

def delta (x : Word) : Word :=
  let y := x + 0xfffffffffffffff6#64
  y &&& y.sshiftRight 63

theorem clipped : ∀ x < 54, 10#64 + delta (.ofNat 64 x) =
    if BitVec.ofNat 64 x < 10#64 then BitVec.ofNat 64 x else 10#64 := by decide +kernel

theorem update (l : Nat) (i : Fin 9) {x : Nat} (hx : x < 54) :
    adjusted l i + delta (.ofNat 64 x) * spread = flags l i (.ofNat 64 x) := by
  rw [adjusted, BitVec.add_assoc, ← BitVec.add_mul, clipped _ hx]
  rfl

def result (v m : Word) : Word :=
  if ((v &&& m) ^^^ m).ult 1#64 then 1 else 0

theorem result_eq (v m : Word) : result v m = if (v &&& m) == m then 1 else 0 := by
  simp only [result, BitVec.ult_iff_toNat_lt, ← BitVec.lt_def, BitVec.lt_one_iff (by decide : 0 < 64),
    BitVec.xor_eq_zero_iff, beq_iff_eq]

/-- LD the two constants. Set the trip count and clear the accumulator. -/
def setup : List (BitVec 32) := [0x00053283, 0x00853303, 0x00900393, 0x00000613]

/-- LD the digit and table entry. ADDI, SRAI and AND form delta.
MUL, ADD and OR update the flags. Advance both pointers and decrement x7. -/
def body : List (BitVec 32) := [
  0x0005b683, 0x01053703, 0xff668693, 0x43f6d793, 0x00f6f6b3, 0x025686b3,
  0x00d706b3, 0x00d66633, 0x00850513, 0x00858593, 0xfff38393]

/-- AND, XOR and SLTIU test for any missing flag. -/
def finish : List (BitVec 32) := [0x00667633, 0x00664633, 0x00163613]

/-- BNE x7,x0,-44 at index 15. RET at index 19. -/
def code := setup ++ body ++ [0xfc039ae3] ++ finish ++ [0x00008067]

abbrev initRun.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (.ld (eR .x10)), r6 := (.ld (bA (eR .x10) (eC 8))), r7 := (eC 9), r12 := (eC 0) }, [], [.valid (mA .x10 8) 8, .valid (mA .x10 0) 8]⟩, (eC 0x1010), .endOfCode, 4, 4⟩
theorem initRun : (symRun {} setup 0x1000#64 5) = some initRun.res := by rfl
abbrev digitRun.res : Result :=
  let e0 := (bA (eR .x10) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.ld (eR .x11))
  let e3 := (bA e2 (eC 0xfffffffffffffff6))
  let e4 := (.bin .sra e3 (eC 63))
  let e5 := (bN e3 e4)
  let e6 := (bM e5 (eR .x5))
  let e7 := (bA e1 e6)
  ⟨⟨{ RegFile.init with r7 := (bA (eR .x7) (eC 0xffffffffffffffff)), r10 := (bA (eR .x10) (eC 8)), r11 := (bA (eR .x11) (eC 8)), r12 := (bO (eR .x12) e7), r13 := e7, r14 := e1, r15 := e4 }, [], [.valid (mA .x10 16) 8, .valid (mA .x11 0) 8]⟩, (eC 0x102c), .endOfCode, 11, 14⟩
theorem digitRun : (symRun {} body 0x1000#64 12) = some digitRun.res := by rfl
abbrev outRun.res : Result :=
  ⟨⟨{ RegFile.init with r12 := (.bin .sltu (bX (bN (eR .x12) (eR .x6)) (eR .x6)) (eC 1)) }, [], []⟩, (eC 0x100c), .endOfCode, 3, 3⟩
theorem outRun : (symRun {} finish 0x1000#64 4) = some outRun.res := by rfl

theorem counts : initRun.res.steps = 4 ∧ initRun.res.cycles = 4 ∧
    digitRun.res.steps = 11 ∧ digitRun.res.cycles = 14 ∧
    outRun.res.steps = 3 ∧ outRun.res.cycles = 3 ∧ code.length = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms clipped
#print axioms update
#print axioms result_eq
#print axioms counts
end Alias29.U2752.VerifyCoverage
