import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the third return and a kept seek step, the start word of frame 514 is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.seek_start {m : Mode} {u w y : MachineState} {j : Nat}
    (b : ThirdReturn m u w j) (kept : TopSeek.Kept w y) :
    TopSeek.word y (Frames.addr 514) 0 = 0x4bbe20 := by
  have st := b.start
  unfold TopSeek.word at st ⊢
  have mem : ∀ p, y.getMem p = w.getMem p := fun p => congrFun kept.mem p
  rw [mem]
  exact st

#print axioms ThirdReturn.seek_start
end Alias29.U2752.HT3.Launch
