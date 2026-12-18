import ReserveWeights
import SmallWindow
namespace Short2755.Primary.RootGame.Wide
open Windows Credit Coverage Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows Reserve
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def nine : Finset (Fin 31) := univ.filter (fun i => i.val ≤ 8)
def lateCap : ℚ := 9/1000

theorem nineBound (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    ∀ i ∈ nine, Cells.weight w i ≤ center w r * Cells.weight tightG i := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem nineSpread (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    center w r * Small.budget + (core w r-center w r)*lateCap +
      (r-core w r)*restCap ≤ Reserve.budget w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms nineBound
#print axioms nineSpread
end
end Short2755.Primary.RootGame.Wide
