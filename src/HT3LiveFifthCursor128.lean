import HT3LaunchFifth2752

/-! Statement and proofs; built by the lead before landing.

After the insertion at frame 128, the return to frame 64 and a kept seek step, the cursor word of frame 128 is 0x48f470. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Insert128.kept_cursor128 {m : Mode} {h : Hash} {s t u w x y z : MachineState}
    (j : Insert128 m h s t u w x) (back : TopSeek.AfterZero (Frames.addr 64) x y)
    (kept : TopSeek.Kept y z) : TopSeek.word z (Frames.addr 128) 28 = 0x48f470 := by
  have hs := j.join.cursor
  have mem : ∀ p, z.getMem p = y.getMem p := fun p => congrFun kept.mem p
  have far := back.keep (Frames.addr 128 + alignToDword (BitVec.ofNat 64 28)) (by decide +kernel)
  unfold TopSeek.word at hs ⊢
  rw [mem, far]
  exact hs

#print axioms Insert128.kept_cursor128
end Alias29.U2752.HT3.Launch
