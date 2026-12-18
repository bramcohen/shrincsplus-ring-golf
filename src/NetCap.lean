import SeventeenCap
namespace Short2755.Primary.RootGame.Net
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure AllRows
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def high (w : Row) := acc*Cap.U w*2^127
def reclaim (u : ℚ) := u * (27/10000)
def fraction (w : Row) : ℚ := if w.cap = 1024 then 30/100 else 65/100
def squareLimit (w : Row) := if w.cap = 1024 then Seventeen.first.second else w.second

theorem ratio (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    r * (27/10000) ≤ high w := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem room (w : Row) (hw : w ∈ tightTable) :
    0 ≤ high w ∧
    (cutoff+2)*(Seventeen.cap w + (2/3)*high w) +
      fraction w * (w.second*scale^2) ≤ squareLimit w*scale^2 ∧
    (w ≠ tightG → squareLimit w = w.second) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
  · intro h; exact False.elim (h rfl)
  all_goals intro _; decide +kernel

theorem shift (w : Row) (hw : w ∈ tightTable) {u : ℚ} (h : u ≤ 2/3) :
    (cutoff+2)*(Seventeen.cap w + u*high w) +
      fraction w * (w.second*scale^2) ≤ squareLimit w*scale^2 := by
  obtain ⟨nn,b,_⟩ := room w hw
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h nn)) (by unfold cutoff; positivity))
    le_rfl).trans b
#print axioms ratio
#print axioms shift
end
end Short2755.Primary.RootGame.Net
