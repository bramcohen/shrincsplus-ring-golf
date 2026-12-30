import SignLogBootLazy2752
import SignLogBootBatch2752

/-! From physical insertion data to all three boot obligations.
See SignLogBootOccupied2752.md and SignLogPhysicalBoot2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000

def BatchInsertion : Prop :=
  ∀ {im : Image} {b : Word} {s t : MachineState} {g : HT3.Loop.Layout}
    {p m : Nat} {ys : TopBatch.Items} {cc : ExecCost},
    HT3.Matched.Blocks im b → s.pc = TopCombine.loc b 300 → HT3.Loop.Input g p m s →
    HT3.Loop.Batch im b g p m s t ys cc → BatchData s t g cc

theorem BootEvents.inventory {h : Hash} {r t : MachineState} (events : BootEvents h r t)
    (batchData : BatchInsertion) (initial : Inventory r) : Inventory t := by
  induction events with
  | start => exact initial
  | read _ eq ih => exact ih.congr eq
  | write _ ptr hi save ih => exact ih.write ptr hi save
  | put _ ptr lo hi room count store fresh _ ih => exact ih.put ptr lo hi room count store fresh
  | tip _ lo hi count input done ih => exact ih.tip lo hi count input done
  | batch _ lo hi site kids capEq maxR code pc input done _ ih =>
    exact ih.batch lo hi site kids capEq maxR input done (batchData code pc input done)

#print axioms BootEvents.inventory
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.LogCap.BootProof
open SignerLog.HT3Walk (BatchInsertion initialInventory)
open SignerLog.Scan.TargetStages.Retry.A5 (returnedRootsGoal launchGoal)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem hitCellsOfBatch (batch : BatchInsertion) : HitCells := by
  intro sk m h r t n first walk _ _ flag
  exact (walk.1.inventory batch (initialInventory first.loaded)).selected walk flag

theorem bootOfBatch (batch : BatchInsertion) : SignFloor.BootGoal :=
  bootOfPhysical (physicalOfCells (hitCellsOfBatch batch))

theorem rootsOfBatch (batch : BatchInsertion) : returnedRootsGoal :=
  rootsOfPhysical (physicalOfCells (hitCellsOfBatch batch))

theorem launchOfBatch (batch : BatchInsertion) : launchGoal :=
  launchOfPhysical (physicalOfCells (hitCellsOfBatch batch))

#print axioms hitCellsOfBatch
#print axioms bootOfBatch
#print axioms rootsOfBatch
#print axioms launchOfBatch
end Alias29.U2752.LogCap.BootProof
