import Alias29TreeStep
import Alias29PkMath
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def P_F : Nat := 131 * 2 ^ 121 - 33
def mulmodC := unpack 32 50 Sections.CODE_mulmod
def coefsC := unpack 32 80 Sections.CODE_coefs
def polyAtC := unpack 32 21 Sections.CODE_poly_at
def NatRegs (s : MachineState) (a b c : Reg) (x : Nat) : Prop :=
  s.getReg a = BitVec.ofNat 64 x ∧ s.getReg b = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getReg c = BitVec.ofNat 64 (x / 2 ^ 128)
/-! ### Arithmetic -/

theorem sltu_toNat (x y : Word) : (if BitVec.ult x y = true then (1 : Word) else 0).toNat = if x.toNat < y.toNat then 1 else 0 := by
  simp only [BitVec.ult, decide_eq_true_eq]; split <;> rfl

/-- `(u << 7) | (h >> 57)`. -/
theorem or57 (u h : Word) (hu : u.toNat < 2 ^ 33) : (u <<< 7 ||| h >>> 57).toNat = u.toNat * 2 ^ 7 + h.toNat / 2 ^ 57 := by
  have hh : h.toNat / 2 ^ 57 < 2 ^ 7 := by have := h.isLt; omega
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : u.toNat * 2 ^ 7 < 2 ^ 64), Nat.or_comm, h1, Nat.add_comm]

/-- `h | (u << 57)` for `h < 2 ^ 57`. -/
theorem or57' (u h : Word) (hh : h.toNat < 2 ^ 57) : (h ||| u <<< 57).toNat = h.toNat + u.toNat % 128 * 2 ^ 57 := by
  have h1 := nat_lor_eq_add_of_shift (b := u.toNat % 128) hh
  rw [Nat.shiftLeft_eq] at h1
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h1]
  congr 1; omega

/-- Quotient and remainder from the estimate `q = H / 131 + 1`, where `H = V / 2 ^ 121` and `S = (H % 131) 2 ^ 121 + V % 2 ^ 121 + 33 * q`. -/
theorem mm_math (V : Nat) (hV : V < P_F * 2 ^ 32) :
    let H := V / 2 ^ 121
    let S := H % 131 * 2 ^ 121 + V % 2 ^ 121 + 33 * (H / 131 + 1)
    H < 2 ^ 40 ∧ S / 2 ^ 121 ≤ 131 ∧
    (S / 2 ^ 121 < 131 → V / P_F = H / 131 ∧ V % P_F = S - 33) ∧
    (¬ S / 2 ^ 121 < 131 → V / P_F = H / 131 + 1 ∧ V % P_F = S - 131 * 2 ^ 121) := by
  intro H S
  have key : ∀ q r, r < P_F → V = P_F * q + r → V / P_F = q ∧ V % P_F = r := fun q r hr h =>
    (Nat.div_mod_unique (by norm_num [P_F])).mpr ⟨by rw [h]; ring, hr⟩
  have hH : H < 2 ^ 40 := by simp only [H]; simp only [P_F] at hV; omega
  refine ⟨hH, by simp only [S, H] at *; omega, fun h => key _ _ ?_ ?_, fun h => key _ _ ?_ ?_⟩ <;> clear key <;>
    simp only [S, H, P_F] at * <;> omega

#print axioms sltu_toNat
#print axioms or57
#print axioms or57'
#print axioms mm_math
end Alias29.Images.FieldTree
