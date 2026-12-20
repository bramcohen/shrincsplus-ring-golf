import Uniform2754HighSourceOrderedEventOrdPinGates
import Uniform2754HighSourceOrderedEventOrdPinBundles

/-! Project the common forest bound to colors, pruning singleton
terms at each root arc. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem cluster_nonneg {f : PinFlow α} (h : 0 ≤ f) : 0 ≤ cluster f := by
  apply le_def.mpr
  intro U
  simp only [zero_coeff,cluster]
  split_ifs
  · exact le_rfl
  · exact coeff_nonneg h U

open ForestMass ForestJoint
namespace Gates
variable (G : Gates) {R : ℕ → Finset Site} {E : Field}
  {t m : ℕ} {x c : Site} (D : Finset Pin) {w : Pin → PinFlow β}

theorem project_edge (he : ∀ s y, 0 ≤ E s y)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, ofDegree 1 (w i))
    {f : PinFlow Pin} {g : PinFlow β} (hf : 0 ≤ f) (h : project D w f ≤ g) :
    project D w (G.edge R E X t x c f) ≤ G.edge R E w t x c g := by
  unfold edge
  split
  · exact (project_one _ _).le
  rw [project_add,project_one]
  apply add_le_add le_rfl
  have h0 : 0 ≤ (if G.hidden (t+1,c) then activePart f else 0) +
      (if G.legal t x c then X (t+1,c) * f else 0) := by
    apply add_nonneg
    · split
      · exact activePart_nonneg hf
      · exact le_rfl
    · split
      · exact mul_nonneg (X_nonneg _) hf
      · exact le_rfl
  refine (project_mul_le D hw (C_nonneg (he _ _)) h0).trans ?_
  rw [project_C,project_add]
  apply mul_le_mul_of_nonneg_left _ (C_nonneg (he _ _))
  apply add_le_add
  · split
    · rw [project_active D hd]
      exact activePart_mono h
    · exact (project_zero _ _).le
  · split
    · exact (project_mul_le D hw (X_nonneg _) hf).trans
        (mul_le_mul (project_X_le D hw _) h (project_nonneg D hw hf) (hw _))
    · exact (project_zero _ _).le

theorem project_tree (he : ∀ s y, 0 ≤ E s y)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, ofDegree 1 (w i)) :
    project D w (G.tree R E X m t x c) ≤ G.tree R E w m t x c := by
  induction m generalizing t x c with
  | zero =>
    rw [tree,tree,project_one]
  | succ m ih =>
    rw [tree,tree]
    have h (z : Site) : 0 ≤ G.tree R E X m (t+1) c z := G.tree_nonneg he X_nonneg
    apply G.project_edge D he hw hd (mul_nonneg (h _) (h _))
    exact (project_mul_le D hw (h _) (h _)).trans
      (mul_le_mul ih ih (project_nonneg D hw (h _)) (G.tree_nonneg he hw))

def forest (R : ℕ → Finset Site) (E : Field) (v : Pin → PinFlow β) (N : ℕ) :=
  ∏ t ∈ range N, ∏ x ∈ R t, ∏ c ∈ kids {x}, cluster (G.tree R E v (N-(t+1)) t x c)

variable {N : ℕ}

theorem project_forest (he : ∀ s y, 0 ≤ E s y)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, ofDegree 1 (w i)) :
    project D w (G.forest R E X N) ≤ G.forest R E w N := by
  unfold forest
  have hn (t : ℕ) (x c : Site) : 0 ≤ cluster (G.tree R E X (N-(t+1)) t x c) :=
    cluster_nonneg (G.tree_nonneg he X_nonneg)
  have hp (t : ℕ) (x : Site) :
      0 ≤ ∏ c ∈ kids {x}, cluster (G.tree R E X (N-(t+1)) t x c) :=
    prod_nonneg fun c _ => hn t x c
  have ht (t : ℕ) :
      0 ≤ ∏ x ∈ R t, ∏ c ∈ kids {x}, cluster (G.tree R E X (N-(t+1)) t x c) :=
    prod_nonneg fun x _ => hp t x
  refine (project_prod_le D _ _ hw (fun t _ => ht t)).trans
    (prod_le_prod (fun t _ => project_nonneg D hw (ht t)) fun t _ => ?_)
  refine (project_prod_le D _ _ hw (fun x _ => hp t x)).trans
    (prod_le_prod (fun x _ => project_nonneg D hw (hp t x)) fun x _ => ?_)
  refine (project_prod_le D _ _ hw (fun c _ => hn t x c)).trans
    (prod_le_prod (fun c _ => project_nonneg D hw (hn t x c)) fun c _ => ?_)
  rw [project_cluster D hd]
  exact cluster_mono (G.project_tree D he hw hd)

end Gates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
