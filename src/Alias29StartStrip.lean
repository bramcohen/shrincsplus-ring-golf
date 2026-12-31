import Alias29PkQueries
import Alias29StartDiv
import Alias29StartBlocks
namespace Alias29.Images.Startup
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def callerClob : List Reg :=
 [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
theorem rv64_divu_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb0 : 0 < b) (hb : b < 2 ^ 64) :
  rv64_divu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
 have hne : BitVec.ofNat 64 b ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hb] at this; simp at this; omega
 apply BitVec.eq_of_toNat_eq
 rw [rv64_divu_toNat _ _ hne, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
  bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
abbrev PC_SG_strip := 17356#64
def CODE_SG_strip := window Hot.packed 3315 7
shrincs_block stripIn := symRun {} ((CODE_SG_strip.drop 0).take 4) (PC_SG_strip + BitVec.ofNat 64 (4*0)) 60
shrincs_block stripOut := symRun {} ((CODE_SG_strip.drop 4).take 3) (PC_SG_strip + BitVec.ofNat 64 (4*4)) 60
end Alias29.Images.Startup
