import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

For the second pair with the hash start 0x48f7f8, the node frame ends before the hash start. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.before_start {m : Mode} {h : Hash} {s v t : MachineState}
    (b : SecondPair m h s v t) (start : TopHash.start t = 0x48f7f8) :
    (t.getReg .x4).toNat + 64 ≤ (TopHash.start t).toNat := by
  rw [b.frame, start]
  decide +kernel

#print axioms SecondPair.before_start
end Alias29.U2752.HT3.Launch
