import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps every word at or above 0x4bbcd8 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.stored_upper {m : Mode} {s u : MachineState} {a : BitVec 256}
    (e : RightEntry m s u a) : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → u.getMem p = s.getMem p := by
  intro p hp
  exact e.keep p (.inr (by omega)) (.inr hp)

#print axioms RightEntry.stored_upper
end Alias29.U2752.HT3.Launch
