import Uniform2752KeygenPath
import HT3FinalKeygen2752
import HT3BeforeKeygen2752
import HT3PendingKeygen2752
import HT3GrandchildKeygen2752
import HT3FrameFiveKeygen2752

/-!
# `TailAt` from the HT3 keygen tails

Each HT3 keygen tail from the frame-2 return point (pc `0x15f8`) ends in the shared exit form
`PendingRead.Ended 0x1020 B` (pc at the return address, status, root `Nodes`, at most `B` blocks,
`cycles = steps + 147 * blocks`). `tailAt_of_ended` turns any such run into
`TailAt M B (M + 17 * B) 94`: the 147 cycles a block are 130 plus 17, and `Keygen.Image2752.finish`
gives the three root calls at `rootAux = 94`.

The instances are `tailAt_of_last` (the left tail, `HT3.Last.reach`), `tailAt_of_right`
(`HT3.Before.reach`), `tailAt_of_pending`, `tailAt_of_grandchild` and `tailAt_of_frameFive`.
The `root` and `pack` cases of `HT3.Launch.Tail` start past the root call and carry their own
`FinalPath` with a larger `rootAux`, so they are not of this form.
-/
set_option autoImplicit false

namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open HT3

/-- The image equality between the HT3 tails and `TailAt`. -/
theorem images2752_keygen : images2752.image .keygen = Keygen.Image2752.image := rfl

/-- The shared exit form of the HT3 keygen tails gives `TailAt`. -/
theorem tailAt_of_ended {t : MachineState} {tree : OracleComp HashSpec (Option Pair)} {M B : Nat}
    (run : SimRun Keygen.Image2752.image t tree M (PendingRead.Ended 0x1020 B)) :
    TailAt M B (M + 17 * B) 94 t := by
  refine ⟨tree, run.conseq le_rfl ?_⟩
  intro u x c out st
  refine ⟨out.blocks, ?_, Keygen.Image2752.finish (images2752.image .sign) Verifier.image u _ out.pc out.nodes⟩
  have := out.price
  have := out.blocks
  omega

/-- The left tail (`HT3.Last.reach`): from pc `0x15f8`, `Loop.Input` and `Context`. -/
theorem tailAt_of_last {t : MachineState} {g : Loop.Layout} {m n d : Nat}
    (pc : t.pc = 0x15f8) (h : Loop.Input g 0x92040 m t) (ctx : Last.Context t g 0x1020 d n) :
    TailAt (Last.limit g n) g.cap (Last.limit g n + 17 * g.cap) 94 t := by
  obtain ⟨tree, run⟩ := Last.reach Matched.keygen TopCall.keygen pc h ctx
  exact tailAt_of_ended (run.conseq le_rfl fun _ _ _ out _ =>
    ⟨out.pc, out.status, out.nodes, out.blocks, out.calls, out.price⟩)

/-- The right tail (`HT3.Before.reach`). -/
theorem tailAt_of_right {t : MachineState} {z : Before.Counts}
    (pc : t.pc = 0x15f8) (h : Before.Initial t 0x1020) (a : Before.Incoming t z)
    (closed : Before.Closed t z) :
    TailAt (Before.limit z) 14366 (Before.limit z + 17 * 14366) 94 t := by
  obtain ⟨tree, run⟩ := Before.reach Matched.keygen TopCall.keygen pc h a closed
  exact tailAt_of_ended (run.conseq le_rfl fun _ _ _ out _ =>
    ⟨out.pc, out.status, out.nodes, out.blocks, out.calls, out.price⟩)

/-- The pending tail (`HT3.PendingRead.reach`). -/
theorem tailAt_of_pending {t : MachineState} {z : Before.Counts}
    (pc : t.pc = 0x15f8) (h : Before.Initial t 0x1020) (a : Before.Incoming t z)
    (d : PendingRead.Ready t) :
    TailAt (PendingRead.limit z) (21549 - z.k) (PendingRead.limit z + 17 * (21549 - z.k)) 94 t := by
  obtain ⟨tree, run⟩ := PendingRead.reach Matched.keygen TopCall.keygen pc h a d
  exact tailAt_of_ended run

/-- The grandchild tail (`HT3.Grandchild.reach`). -/
theorem tailAt_of_grandchild {t : MachineState} {z : Grandchild.Sizes}
    (pc : t.pc = 0x15f8) (p : Grandchild.Installed t 0x1020) (a : Grandchild.Input t z)
    (closed : Grandchild.Closed t z) :
    TailAt (Grandchild.limit z) (23041 - z.k) (Grandchild.limit z + 17 * (23041 - z.k)) 94 t := by
  obtain ⟨tree, run⟩ := Grandchild.reach Matched.keygen TopCall.keygen pc p a closed
  exact tailAt_of_ended run

/-- The frame-five tail (`HT3.FrameFive.reach`). -/
theorem tailAt_of_frameFive {t : MachineState} {z : FrameFive.Sizes}
    (pc : t.pc = 0x15f8) (p : Grandchild.Installed t 0x1020) (h : FrameFive.Header t)
    (v : FrameFive.Input t z) (four : FrameFive.Closed t z) (three : FrameFive.Third t z) :
    TailAt (FrameFive.limit z) (24533 - z.k) (FrameFive.limit z + 17 * (24533 - z.k)) 94 t := by
  obtain ⟨tree, run⟩ := FrameFive.reach Matched.keygen TopCall.keygen pc p h v four three
  exact tailAt_of_ended run

#print axioms tailAt_of_ended
#print axioms tailAt_of_last
#print axioms tailAt_of_right
#print axioms tailAt_of_pending
#print axioms tailAt_of_grandchild
#print axioms tailAt_of_frameFive
end Alias29.U2752.KeygenPath
