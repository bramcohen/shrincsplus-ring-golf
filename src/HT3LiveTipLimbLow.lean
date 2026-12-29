import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

The low limb of the tip value is the low word of its two limb sum. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem tip_limb_low {l r : Word} {a : BitVec 256}
    (val : l.toNat + 2^64 * r.toNat = tipValue a) :
    l = BitVec.ofNat 64 (tipValue a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← val, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt l.isLt).symm

#print axioms tip_limb_low
end Alias29.U2752.HT3.Launch
