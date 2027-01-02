import SignPathTables
import SignOwnerPathDivide

/-! The three concrete owner rows consumed by the path divider. -/
namespace Alias29.U2752.Signer.Scan.PathData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerPath (Height height)
set_option autoImplicit false

theorem Table.owner {s : MachineState} (t : Table s) (l : Height) :
    OwnerPath.Table l s := by
  intro i hi
  have size : (row (height l)).length = OwnerPath.top l + 1 := by cases l <;> rfl
  have rd := t (height l) (by cases l <;> decide) i (by rw [size]; omega)
  rw [show OwnerPath.tab l i = HT3.word (addr (height l) i) from rfl, rd]
  cases l <;> simp only [OwnerPath.top,OwnerPath.byHeight] at hi <;> interval_cases i <;> decide

end Alias29.U2752.Signer.Scan.PathData
