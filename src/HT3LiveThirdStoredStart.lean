import HT3LiveThirdEntrySafe
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the third entry, the start word of frame 514 is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.stored_start {m : Mode} {h : Hash} {s v u : MachineState}
    (e : ThirdEntry m h s v u) : TopSeek.word u (Frames.addr 514) 0 = 0x4bbe20 := by
  obtain ⟨t,_,tip,_⟩ := e.trace
  have q := tip.start
  unfold TopHash.start at q
  have km : ∀ p, t.getMem p = v.getMem p := fun p => congrFun tip.kept.mem p
  rw [tip.frame, km] at q
  have h0 : Frames.addr 514 + alignToDword (BitVec.ofNat 64 0) = Frames.addr 514 := by
    decide +kernel
  unfold TopSeek.word
  rw [h0, e.safe_read (by unfold thirdSafe; decide +kernel)]
  exact q

#print axioms ThirdEntry.stored_start
end Alias29.U2752.HT3.Launch
