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

abbrev initRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.ld (.reg .x10)), r6 := (.ld (.bin .add (.reg .x10) (.c 8#64))), r7 := (.c 9#64), r12 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1010#64), .endOfCode, 4, 4⟩
theorem initRun : (symRun {} setup 0x1000#64 5) = some initRun.res := by rfl
abbrev digitRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.ld (.reg .x11))
  let e3 : E := (.bin .add e2 (.c 0xfffffffffffffff6#64))
  let e4 : E := (.bin .sra e3 (.c 63#64))
  let e5 : E := (.bin .and e3 e4)
  let e6 : E := (.bin .mul e5 (.reg .x5))
  let e7 : E := (.bin .add e1 e6)
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.reg .x7) (.c 0xffffffffffffffff#64)), r10 := (.bin .add (.reg .x10) (.c 8#64)), r11 := (.bin .add (.reg .x11) (.c 8#64)), r12 := (.bin .or (.reg .x12) e7), r13 := e7, r14 := e1, r15 := e4 }, [], [.valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x11)), 0#64⟩ 8]⟩, (.c 0x102c#64), .endOfCode, 11, 14⟩
theorem digitRun : (symRun {} body 0x1000#64 12) = some digitRun.res := by rfl
abbrev outRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.bin .sltu (.bin .xor (.bin .and (.reg .x12) (.reg .x6)) (.reg .x6)) (.c 1#64)) }, [], []⟩, (.c 0x100c#64), .endOfCode, 3, 3⟩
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
