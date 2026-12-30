import SignLogCapMeterPrice2752
import SignLogIndexedPrice2752

/-! See docs/reduction/LogCapBootReserve2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf
open SignerLog (sub)
open SignerLog.Scan.TargetStages (visit)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false

variable {sk : SecretKey} {m : Message}

theorem metered_paths (paid : PaidAfterBoot sk m) : BootPaths sk m := by
  refine paths_of_price ?_ paid
  intro h
  exact ⟨fun u => u.pc = 0x1010, common_price sk m h, fun _ pc => pc⟩

theorem metered_cover (paid : PaidAfterBoot sk m) : CapActualCover sub visit sk m :=
  (metered_paths paid).actualCover

#print axioms metered_paths
#print axioms metered_cover
end Alias29.U2752.LogCap.BootProof
