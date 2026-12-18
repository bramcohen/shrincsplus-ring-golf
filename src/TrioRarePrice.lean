import TrioCluster
import TrioBranchTerms
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Shared
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000
variable (i : Fin 31)
def clusterFee := Cells.weight Windows.G i * (ActiveCert.size i * clusterRate (load i))
def uncluttered := Cells.weight Windows.G i * umean (Helpers i)
    (fun B => if cluster B then 0 else umean (Draw i) (fun x => price (observed i B x)))

theorem omitCluster :
    ActiveCert.cell i price ≤ uncluttered i + clusterFee i := by
  unfold ActiveCert.cell uncluttered clusterFee
  rw [byRoute,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (clusterProbability (q:=load i)) (ActiveCert.positive i)))
  rw [←umean_mul_left,←umean_add]
  apply umean_mono
  intro B
  by_cases hc : cluster B
  · let _ : Nonempty (Draw i) := ⟨(0,fun _ => (0,0))⟩
    rw [if_pos hc,if_pos hc,zero_add,mul_one,←umean_const (Draw i) (ActiveCert.size i)]
    apply umean_mono
    intro x
    unfold observed
    let H := (split i).unpack.symm (affix B x.1,x.2)
    have hn : 0 ≤ obs i H := umean_nonneg (RootPrice.nn _ _)
    have he : price (obs i H) ≤ obs i H := by simpa using optimal hn
    apply he.trans
    rw [←umean_const Choice (ActiveCert.size i)]
    apply umean_mono
    intro t
    unfold RootPrice.score
    split
    · exact le_rfl
    · exact ActiveCert.positive i
  simp only [if_neg hc,mul_zero,add_zero,le_refl]

theorem clusterTotal : clusterFee 6 + clusterFee 7 + clusterFee 8 ≤ 5/10^12 := by decide +kernel
theorem removeTrio :
    ActiveCert.three price ≤ uncluttered 6 + uncluttered 7 + uncluttered 8 + 5/10^12 := by
  unfold ActiveCert.three
  linarith only [omitCluster 6,omitCluster 7,omitCluster 8,clusterTotal]

def afterCut (f : Helpers i → Matrix (load i) → ℚ) := amount i (fun B R => if cluster B then 0 else f B R)
theorem chargeRemainder (T : ℕ → ℚ → ℚ) (diag repair : Helpers i → Matrix (load i) → ℚ)
    (h : ∀ B R, umean (Light.Guards i) (fun a => price (observed i B (R,a))) ≤
      diag B R + fullBill T i B R + repair B R) :
    ActiveCert.cell i price ≤ afterCut i diag + afterCut i (fullSiblings T i) +
      afterCut i (step43 i T) + afterCut i (step42 i T) + afterCut i (through41 i T) +
      afterCut i repair + clusterFee i := by
  apply (omitCluster i).trans
  apply add_le_add_left
  unfold uncluttered afterCut amount
  simp only [←mul_add,←umean_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply umean_mono
  intro B
  by_cases hc : cluster B
  · simp only [if_pos hc,add_zero,umean_const,le_refl]
  simp only [if_neg hc]
  rw [umean_prod]
  apply umean_mono
  intro R
  have e := h B R
  rw [partitionBill,classify] at e
  simp only [add_assoc] at e ⊢
  exact e
#print axioms removeTrio
#print axioms chargeRemainder
end
end Short2755.Primary.TrioCross
