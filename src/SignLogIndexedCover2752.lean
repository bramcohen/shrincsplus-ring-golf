import SignLogIndexedBoot2752
import SignLogCapTail2752

/-! The actual image cover from the stopped physical driver.
See SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf
open SignerLog (sub)
open SignerLog.Scan.TargetStages (visit)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {sk : SecretKey} {m : Message}

theorem BootPaths.actualCover (d : BootPaths sk m) : CapActualCover sub visit sk m :=
  CapActualCover.ofStopped d.stops

theorem RootPaths.actualCover (d : RootPaths sk m) : CapActualCover sub visit sk m :=
  CapActualCover.ofStopped d.stops

#print axioms BootPaths.actualCover
#print axioms RootPaths.actualCover
end Alias29.U2752.LogCap
