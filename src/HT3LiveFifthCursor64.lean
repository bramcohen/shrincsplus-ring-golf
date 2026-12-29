import HT3LaunchFifth2752

/-! Statement and proofs; built by the lead before landing.

After the return to frame 64 and a kept seek step, the cursor word of frame 64 is zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem afterZero_kept_cursor64 {x y z : MachineState}
    (back : TopSeek.AfterZero (Frames.addr 64) x y) (kept : TopSeek.Kept y z) :
    TopSeek.word z (Frames.addr 64) 28 = 0 := by
  have hs := back.cursor
  have mem : ∀ p, z.getMem p = y.getMem p := fun p => congrFun kept.mem p
  unfold TopSeek.word at hs ⊢
  rw [mem]
  exact hs

#print axioms afterZero_kept_cursor64
end Alias29.U2752.HT3.Launch
