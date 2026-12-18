import RootCountExp
namespace Short2755.Primary.RootGame.CountCert
open Windows Second
open _root_.Short2755.Primary.Grid.Join.Measure
set_option maxHeartbeats 300000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section

theorem table (w : Row) (hw : w ∈ tightTable) : @Cert (Cap.rowData w) := by
  simp [tightTable] at hw
  unfold Cert
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms table
end
end Short2755.Primary.RootGame.CountCert
