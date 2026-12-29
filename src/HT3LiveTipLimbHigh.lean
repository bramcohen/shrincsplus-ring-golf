import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

The high limb of the tip value is the high word of its two limb sum. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem tip_limb_high {l r : Word} {a : BitVec 256}
    (val : l.toNat + 2^64 * r.toNat = tipValue a) :
    r = BitVec.ofNat 64 (tipValue a / 2^64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← val, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt l.isLt, Nat.zero_add, Nat.mod_eq_of_lt r.isLt]

#print axioms tip_limb_high
end Alias29.U2752.HT3.Launch
