import Uniform2754HighSourceOrderedEventOrdPinProjectForest
import Uniform2754HighSourceOrderedEventOrdPinColorCover

/-! Bound one whole shared layer via projected gates. The scalar cover
hypothesis separates completion from the forest evaluation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]
open ForestMass ForestJoint

variable {R : ℕ → Finset Site} {E : Field} {N : ℕ} {P : Finset Pin}

theorem zeroArc_nonneg (he : ∀ s y, 0 ≤ E s y) (t : ℕ) (x c : Site) :
    0 ≤ arc R (fun _ => 0) P E (N-(t+1)) t x c := by
  apply le_def.mpr
  intro A
  change 0 ≤ leg _ _ _ _ _ _ _ A
  unfold leg
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg (he _ _) (label_nonneg (fun _ => le_rfl) he _ _ _ _)

theorem zeroBundles_nonneg (he : ∀ s y, 0 ≤ E s y) :
    0 ≤ bundles R (fun _ => 0) P E N :=
  prod_nonneg fun t _ => prod_nonneg fun x _ => prod_nonneg fun c _ =>
    cluster_nonneg (zeroArc_nonneg he t x c)

namespace Gates

def Admits (G : Gates) (R : ℕ → Finset Site) (P : Finset Pin) :=
  (∀ i, i ∉ P → G.hidden i) ∧
  (∀ s y z, canonLeg (R s) P s y z → G.legal s y z)

theorem bundles_le {G : Gates} (he : ∀ s y, 0 ≤ E s y) (hg : G.Admits R P) :
    bundles R (fun _ => 0) P E N ≤ G.forest R E X N := by
  unfold bundles forest
  have hn (t : ℕ) (x c : Site) : 0 ≤ cluster (arc R (fun _ => 0) P E (N-(t+1)) t x c) :=
    cluster_nonneg (zeroArc_nonneg he t x c)
  refine prod_le_prod
    (fun t _ => prod_nonneg fun x _ => prod_nonneg fun c _ => hn t x c) fun t _ => ?_
  refine prod_le_prod (fun x _ => prod_nonneg fun c _ => hn t x c) fun x _ => ?_
  exact prod_le_prod (fun c _ => hn t x c) fun c _ =>
    cluster_mono (G.arc_bound he hg.1 hg.2)

theorem layer_le {ι : Type} (D : Finset Pin) (A : Finset β)
    (s : Finset ι) (G : ι → Gates) (w : ι → Pin → PinFlow β)
    (completion : Finset Pin → ℝ) (he : ∀ t x, 0 ≤ E t x)
    (hw : ∀ j ∈ s, ∀ i, 0 ≤ w j i)
    (hd : ∀ j ∈ s, ∀ i, ofDegree 1 (w j i))
    (hc : ∀ U ∈ D.powersetCard A.card, completion U ≤
      ∑ j ∈ s, if (G j).Admits R U then (∏ i ∈ U, w j i).coeff A else 0) :
    (∑ U ∈ D.powersetCard A.card,
      (bundles R (fun _ => 0) U E N).coeff U * completion U) ≤
      ∑ j ∈ s, ((G j).forest R E (w j) N).coeff A := by
  refine project_cover D A s _ (fun j => (G j).forest R E X N) w _ hd ?_
    (fun j hj => (G j).project_forest D he (hw j hj) (hd j hj))
  intro U hU
  refine (mul_le_mul_of_nonneg_left (hc U hU)
    (coeff_nonneg (zeroBundles_nonneg he) U)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h : 0 ≤ (∏ i ∈ U, w j i).coeff A :=
    coeff_nonneg (prod_nonneg fun i _ => hw j hj i) A
  split
  · rename_i hg
    exact mul_le_mul_of_nonneg_right (le_def.mp (bundles_le he hg) U) h
  · rw [mul_zero]
    have hn : 0 ≤ (G j).forest R E X N :=
      prod_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
        cluster_nonneg ((G j).tree_nonneg he X_nonneg)
    exact mul_nonneg (coeff_nonneg hn U) h

#print axioms layer_le
end Gates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
