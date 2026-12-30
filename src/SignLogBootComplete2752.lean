import SignLogBootOccupied2752
import SignLogHT3BatchOccupied2752

/-! Close the installed boot obligations as in SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
set_option autoImplicit false

theorem installedBatchInsertion : BatchInsertion := by
  intro im b s t g p m ys cc code pc input batch i hi
  exact batchOccupied code pc input batch i hi

#print axioms installedBatchInsertion
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.LogCap.BootProof
open SignerLog.HT3Walk (installedBatchInsertion)
open SignerLog.Scan.TargetStages.Retry.A5 (returnedRootsGoal launchGoal)
set_option autoImplicit false

theorem physicalBootGoal : SignFloor.BootGoal := bootOfBatch installedBatchInsertion

theorem physicalReturnedRootsGoal : returnedRootsGoal := rootsOfBatch installedBatchInsertion

theorem physicalLaunchGoal : launchGoal := launchOfBatch installedBatchInsertion

#print axioms physicalBootGoal
#print axioms physicalReturnedRootsGoal
#print axioms physicalLaunchGoal
end Alias29.U2752.LogCap.BootProof
