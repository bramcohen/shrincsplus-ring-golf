import SignLogOwnerPhysicalRows2752

/-! See SignLogOwnerRows2752.md. -/
noncomputable section
namespace Alias29.U2752
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem installedCompleteOfPhysicalOwners : images2752.Completeness :=
  installedCompleteOfOwnerRows InstalledRows.physicalOwners

/-- CERT.2.ASM for the installed capped signer. -/
theorem images2752_complete_capped : images2752.Completeness :=
  installedCompleteOfPhysicalOwners

#print axioms images2752_complete_capped
#print axioms installedCompleteOfPhysicalOwners
end Alias29.U2752
end
