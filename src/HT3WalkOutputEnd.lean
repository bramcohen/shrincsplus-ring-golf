import HT3LaunchLazyPool2752
import Top2752ScanUseLay

/-! Statement and proofs; built by the lead before landing.

Every frame's output list ends inside the installed memory. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.HT3.Launch.Group.Lazy (base base_word base_mono base_end)
set_option autoImplicit false

theorem output_end {j : Nat} (hj : j < 824) :
    outAt j + 4 * Alias29.U2752.HT3.Frames.capacity j ≤ 0x830000 := by
  have up : base (j + 1) ≤ base 824 := base_mono (by omega)
  have step : base (j + 1) = base j + 72 * Alias29.U2752.HT3.Frames.capacity j := rfl
  have fin := base_end
  have small : base j < 2 ^ 64 := by
    have := base_mono (show j ≤ 824 by omega)
    omega
  have lw : (Alias29.U2752.HT3.Frames.lists j).toNat = base j := by
    rw [base_word, Alias29.U2752.HT3.Frames.w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [out_eq j hj, lw]
  omega

#print axioms output_end
end Alias29.U2752.Top.Mem
