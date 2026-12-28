import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

A right entry state keeps every word from 0x94008 up to 0x96018 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.pair_memory {m : Mode} {s u : MachineState} {a : BitVec 256} (e : RightEntry m s u a)
    (p : Word) (lo : 0x94008 ≤ p.toNat) (hi : p.toNat < 0x96018) : u.getMem p = s.getMem p :=
  e.keep p (.inr (by omega)) (.inl (by omega))

#print axioms RightEntry.pair_memory
end Alias29.U2752.HT3.Launch
