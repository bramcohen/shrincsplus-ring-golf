import HT3LazyGroup131Survives32
import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 32 survive the group of four at frame 131 whose destination is 0x3ca650. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem FourRun.waiting32_of_131 {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word}
    {d : Addresses} {p : Nat} {key : Word} (group : FourRun m h s u v w 131 d p)
    (parent : d.parent = 0x3ca650) (pending : Waiting u 32 0x321030 key) :
    Waiting v 32 0x321030 key := by
  have keep := group.toBuilt.preserved
  rw [parent] at keep
  exact pending.move keep group131_survives32

#print axioms FourRun.waiting32_of_131
end Alias29.U2752.HT3.Launch.Group
