import HT3LazyComparedLive
import HT3LazyComparedLink

/-! Statement and proofs; built by the lead before landing.

The step word of any heap frame lies far above the tree-index word 0x2008. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem compare_tree_ne {j : Nat} (hj : j ≤ 824) : Frames.addr j + 24 ≠ (0x2008 : Word) := by
  intro eq
  have current := Frames.addr_nat hj
  have n : (24 : Word).toNat = 24 := rfl
  have bound : (Frames.addr j + 24).toNat = (Frames.addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have e := congrArg BitVec.toNat eq
  rw [bound] at e
  change _ = 0x2008 at e
  omega

#print axioms compare_tree_ne
end Alias29.U2752.HT3.Launch.Group
