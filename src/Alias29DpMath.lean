import Alias29StartBase
import Alias29Sections
namespace Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def MemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
 ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a
def Ret (s t : MachineState) (clob : List Reg) (rs : List (Nat × Nat)) : Prop :=
 t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved clob s t ∧ MemEqOutside rs s t
def leafClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
theorem bv_shl_ofNat_toNat (n k : Nat) (_hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
  (BitVec.ofNat 64 n <<< k).toNat = n * 2 ^ k := by
 have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
 have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) hbound
 rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
  Nat.mod_eq_of_lt hbound]
theorem bv_shl_ofNat_eq (n k : Nat) (hk : k < 64) (hbound : n * 2 ^ k < 2 ^ 64) :
  BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
 apply BitVec.eq_of_toNat_eq
 rw [bv_shl_ofNat_toNat n k hk hbound, bv_ofNat_toNat_of_lt hbound]
def CODE_build_dp0_only := unpack 32 47 Sections.CODE_build_dp0_only
theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
 have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)
end Alias29.Images.Dp
