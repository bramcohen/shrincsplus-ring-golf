import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

For the second pair with the hash start 0x48f7f8, the hash start is eight byte aligned. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.start_aligned {m : Mode} {h : Hash} {s v t : MachineState}
    (_b : SecondPair m h s v t) (start : TopHash.start t = 0x48f7f8) :
    (TopHash.start t).toNat % 8 = 0 := by
  rw [start]
  decide +kernel

#print axioms SecondPair.start_aligned
end Alias29.U2752.HT3.Launch
