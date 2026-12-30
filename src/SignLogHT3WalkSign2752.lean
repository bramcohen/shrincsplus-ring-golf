import SignLogHT3WalkHandoff2752
import SignLogHT3LaunchFixed2752

/-! See docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Frame-5 handoff and the closing budget".

The HT3 walk bound into the launch.

* `First.walk_done` : from `First sk h r`, a `FixedSegment` of the signer-log image to
  `Low.done` (pc 0x1010) within 228,327 blocks and 4,318,522,852 ordinary cycles. The walk
  takes 99,730 and 975,912,094. At the frame-5 cut, the low tail adds at most 34,700 and
  3,335,764,721. The root's selected return finishes at once.
* `sign_done` : the signer from its tree state to `Low.done` within 609,051 blocks and
  4,408,522,852 ordinary cycles (worker 9's `launch_bind`).
-/
namespace Alias29.U2752.HT3.Launch.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {sk : SecretKey} {h : Hash} {r : MachineState}

theorem walk_done (a : First sk h r) :
    FixedSegment SignerLog.image h SignerLog.HT3Return.Low.done r 228327 4318522852 := by
  refine (a.walk.bind (b' := 128597) (o' := 3342610758) ?_).weaken (by omega) (by omega)
  intro t e
  rcases e with x5 | ⟨v, ret⟩
  · obtain ⟨z, ho⟩ := a.handoff x5
    have hb := SignerLog.HT3Return.Low.blocks_le z
    have hp := SignerLog.HT3Return.Low.phi_le z
    exact (ho.tail h).weaken (by omega) (by omega)
  · have d : SignerLog.HT3Return.Low.done t := by
      unfold SignerLog.HT3Return.Low.done; rw [ret.pc]; decide
    exact (FixedSegment.next d).weaken (by omega) (by omega)

#print axioms walk_done
end Alias29.U2752.HT3.Launch.First

namespace Alias29.U2752.SignerLog.HT3Builder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem sign_done (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h HT3Return.Low.done (treeState (initialState sub .sign (sk, m))) 609051
      4408522852 :=
  launch_bind sk m h fun _ a => a.walk_done

#print axioms sign_done
end Alias29.U2752.SignerLog.HT3Builder
