import CoverageWords
import Alias29StartBase
namespace Alias29.U2752.VerifyCoverage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen Uniform2752.CountScreen.Coverage
set_option autoImplicit false
set_option maxRecDepth 5500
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
def setup : List (BitVec 32) := [0x00053283, 0x00853303, 0x00900393, 0x00000613]
def body : List (BitVec 32) := [
 0x0005b683, 0x01053703, 0xff668693, 0x43f6d793, 0x00f6f6b3, 0x025686b3,
 0x00d706b3, 0x00d66633, 0x00850513, 0x00858593, 0xfff38393]
def finish : List (BitVec 32) := [0x00667633, 0x00664633, 0x00163613]
def code := setup ++ body ++ [0xfc039ae3] ++ finish ++ [0x00008067]
shrincs_block initRun := symRun {} setup 0x1000#64 5
shrincs_block digitRun := symRun {} body 0x1000#64 12
shrincs_block outRun := symRun {} finish 0x1000#64 4
#print axioms clipped
#print axioms update
#print axioms result_eq
end Alias29.U2752.VerifyCoverage
