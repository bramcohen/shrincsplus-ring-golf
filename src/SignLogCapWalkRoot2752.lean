import SignLogCapWalkWindow2752
import SignLogCapMenuFinish2752

/-! The last call is the root of the menu. The two ordinary windows
cost 23 and 29 cycles. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Root (packet request answer)
open LogCap.OwnerWalk (Leg)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t u : MachineState} {g : Args} {q : Hash}

theorem RootSetup.charge (ready : RootSetup g s u) (v : Valid g)
    (path : Prefix SignerLog.image q ownerStop u t 50) : Leg q u t 1 52 := by
  obtain ⟨a,ea,op,pa,ca,_,_⟩ := Cached.root_packet_walk ready.pc v ready.ready
    (v.half (show 0<2 by decide) s) (v.half (show 1<2 by decide) s) ready.left ready.right
  have pre := packet.run q ea (by rw [ready.pc]; decide) (by rw [ready.pc]; decide)
  have call := request.hash q (by rw [pa]; rfl) op.op op.mode op.valid
  obtain ⟨w,et,_,_⟩ := Cached.answer_walk pa v ca (q (hashInput a))
  have pc : (writeHash a (q (hashInput a))).pc = 0x6fc0 := congrArg (· + 4) pa
  have post := answer.run q et (by rw [pc]; decide) (by rw [pc]; decide)
  have all : Prefix SignerLog.image q ownerStop u w 50 := (pre.trans call).trans post
  have eq : t = w := congrArg Prod.fst ((path 0).symm.trans (all 0))
  have x := packet.charge q ea (by rw [ready.pc]; decide) (by rw [ready.pc]; decide)
  have y := request.issue q (by rw [pa]; rfl) op.op op.mode op.valid (by rw [op.input]; rfl)
  have z := answer.charge q et (by rw [pc]; decide) (by rw [pc]; decide)
  rw [eq]
  exact (x.trans y).trans z

#print axioms RootSetup.charge
end Alias29.U2752.Signer.Scan.Stores.Menu
