import RootSizeVector
import RootAssembleDirect
namespace Short2755.Primary.RootSize
open ShrincsGolfCandidate.CodeW Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
open RootGame RootGame.Assemble
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

def costG (i : Fin 31) := Cells.weight tightG i * umean (split i).B (scaled i)
def others (z : ℚ) := (∑ i ∈ univ \ ({6,7,8} : Finset (Fin 31)), costG i) +
    RootInactive.amount tightG price + z
theorem splitG (z : ℚ) :
    both tightG price + z ≤ others z + costG 6 + costG 7 + costG 8 := by
  apply (add_le_add (add_le_add (window tightG) le_rfl) le_rfl).trans
  change (∑ i, costG i) + RootInactive.amount tightG price + z ≤ _
  rw [←sum_sdiff (subset_univ ({6,7,8} : Finset (Fin 31)))]
  simp only [others,sum_insert (show (6 : Fin 31) ∉ ({7,8} : Finset (Fin 31)) by decide),
    sum_insert (show (7 : Fin 31) ∉ ({8} : Finset (Fin 31)) by decide),sum_singleton]
  exact le_of_eq (by ring)

theorem sufficientG (z : ℚ)
    (hm : both tightG id + z ≤ RootInactive.room tightG)
    (hp : others z + costG 6 + costG 7 + costG 8 ≤ 10449/10^6) :
    RootGame.Assemble.direct true tightG z :=
  ⟨hm,(splitG z).trans (hp.trans (by decide +kernel))⟩
#print axioms sufficientG
end
end Short2755.Primary.RootSize
