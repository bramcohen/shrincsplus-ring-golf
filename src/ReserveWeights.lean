import ReserveCap
namespace Short2755.Primary.RootGame.Reserve
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem lighter (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    ∀ i ∈ range13, Cells.weight w i ≤ core w r * Cells.weight tightG i := by
  by_cases e : factor w = 0
  · rw [core, if_pos e]
    exact fun i _ => (ratios w r h).2.2.2.1 i
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | exact False.elim (e rfl) | decide +kernel
theorem tightest (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    ∀ i ∈ trio, Cells.weight w i ≤ center w r * Cells.weight tightG i := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms lighter
#print axioms tightest
end
end Short2755.Primary.RootGame.Reserve
