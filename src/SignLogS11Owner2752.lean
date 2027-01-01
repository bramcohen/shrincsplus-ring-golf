import SignLogS11Complete2752
import SignLogUpperAssembly2752

/-! The three upper rows from installed returns. See S11Outer2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem installedCompleteOfOwnerRows
    (owner : ∀ sk m, InstalledRows.OwnerRows sk m) :
    images2752.Completeness :=
  installedCompleteOfCappedRows (InstalledRows.rows_of_returned
    (fun sk m g p pair => (LogCap.BootProof.topAgreement sk m g p pair).returned) owner)

#print axioms installedCompleteOfOwnerRows
end Alias29.U2752
