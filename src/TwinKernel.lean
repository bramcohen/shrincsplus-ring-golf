import TwinGrid
import SiblingStages
namespace Short2755.Primary.Trio.Track.Sibling
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

open Block
variable (q : ℕ) (seven : Bool)
theorem tablePositive (t : Fin 14) (k r n d : ℕ) (b : k+r≤q) :
    0 ≤ tableRow seven t q k r n d := by
  obtain ⟨I,M,disj,rfl,rfl⟩ := maskExists q k r b
  let x : Phys := Classical.choice (Fintype.card_pos_iff.mp (by rw [Trio.card];norm_num))
  let α := pulseAlphabet x seven t I M
  let : ∀ j,Fintype (α.A j) := α.finite
  rw [←rowEquality seven t I M disj n d x]
  exact rankPositive t d α.G α.P α.F α.nn n

def pulseKernel : Kernel where
  edge := fun s k r n d => if k+r≤q then tableRow seven (stageAt s) q k r n d else 0
  pos := by
    intro s k r n d
    split
    · exact tablePositive _ _ _ _ _ _ _ (by assumption)
    · exact le_rfl

theorem pulseReady (x : Phys) (h : ordinaryTarget x seven) :
    realized x seven q (pulseKernel q seven) := by
  intro t I M disj early
  refine ⟨pulseAlphabet x seven t I M,planModel x seven t I M h early,?_⟩
  intro n d
  have m : I.card+M.card≤q := by
    rw [←card_union_of_disjoint disj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin q)
  change rowMass t d n (pulseAlphabet x seven t I M) ≤ _
  rw [rowEquality _ _ _ _ disj]
  simp only [pulseKernel,if_pos m,atFin,le_refl]

#print axioms pulseReady
end
end Short2755.Primary.Trio.Track.Sibling
