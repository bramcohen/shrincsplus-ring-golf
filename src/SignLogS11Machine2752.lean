import SignLogS11Complete2752
import SignLogInstalledMachine2752

/-! Direct integration with the installed machine rows. See S11Outer2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem installedCompleteOfMachineRows
    (machine : ∀ sk m, InstalledRows.MachineRows sk m) :
    images2752.Completeness :=
  installedCompleteOfCappedRows (InstalledRows.rows_of_machine machine)

#print axioms installedCompleteOfMachineRows
end Alias29.U2752
