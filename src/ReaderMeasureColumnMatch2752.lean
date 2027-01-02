import SignLogInstalledGridPool2752

/-! Match exact column labels across finite row carriers with different cardinalities. -/
namespace Uniform2752.Reader.Prep.Measure.ColumnMatch

open Finset
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (prodMean ignoreMean)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private def productFibre {A B K : Type} (label : A → K) (k : K) :
    {x : A × B // label x.1 = k} ≃ {x : A // label x = k} × B where
  toFun x := (⟨x.val.1, x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem label_mean {A K : Type} [Fintype A] (label : A → K) (k : K) :
    (𝔼 x : A, if label x = k then (1 : ℚ) else 0) =
      (Fintype.card {x // label x = k} : ℚ) / Fintype.card A := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_subtype]

variable {A B K : Type} [Fintype A] [Fintype B] (left : A → K) (right : B → K)

theorem cross_count [Nonempty A] [Nonempty B]
    (law : ∀ H : K → ℚ, (𝔼 x : A, H (left x)) = 𝔼 y : B, H (right y)) (k : K) :
    Fintype.card {x // left x = k} * Fintype.card B =
      Fintype.card {x // right x = k} * Fintype.card A := by
  have h := law (fun j => if j = k then 1 else 0)
  simp only [label_mean] at h
  have a : (Fintype.card A : ℚ) ≠ 0 := by positivity
  have b : (Fintype.card B : ℚ) ≠ 0 := by positivity
  exact_mod_cast (div_eq_div_iff a b).mp h

private def fibreMatch
    (counts : ∀ k, Fintype.card {x // left x = k} * Fintype.card B =
      Fintype.card {x // right x = k} * Fintype.card A) (k : K) :
    {x : A × B // left x.1 = k} ≃ {x : B × A // right x.1 = k} :=
  (productFibre left k).trans <|
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact counts k)).trans (productFibre right k).symm

def ofCounts
    (counts : ∀ k, Fintype.card {x // left x = k} * Fintype.card B =
      Fintype.card {x // right x = k} * Fintype.card A) :
    (A × B) ≃ (B × A) :=
  ((Equiv.sigmaFiberEquiv (left ∘ Prod.fst)).symm.trans
    (Equiv.sigmaCongrRight (fibreMatch left right counts))).trans
      (Equiv.sigmaFiberEquiv (right ∘ Prod.fst))

theorem ofCounts_label
    (counts : ∀ k, Fintype.card {x // left x = k} * Fintype.card B =
      Fintype.card {x // right x = k} * Fintype.card A) (p : A × B) :
    right (ofCounts left right counts p).1 = left p.1 :=
  (fibreMatch left right counts (left p.1) ⟨p, rfl⟩).property

def ofColumnMeans {J : Type} [Nonempty A] [Nonempty B]
    (L : J → A → K) (R : J → B → K)
    (law : ∀ j (H : K → ℚ), (𝔼 x : A, H (L j x)) = 𝔼 y : B, H (R j y))
    (j : J) : (A × B) ≃ (B × A) :=
  ofCounts (L j) (R j) (cross_count (L j) (R j) (law j))

theorem ofColumnMeans_label {J : Type} [Nonempty A] [Nonempty B]
    (L : J → A → K) (R : J → B → K)
    (law : ∀ j (H : K → ℚ), (𝔼 x : A, H (L j x)) = 𝔼 y : B, H (R j y))
    (j : J) (p : A × B) :
    R j (ofColumnMeans L R law j p).1 = L j p.1 :=
  ofCounts_label (L j) (R j) _ p

theorem replication_mean [Nonempty B] (H : A → ℚ) :
    (𝔼 x : A × B, H x.1) = 𝔼 a : A, H a := by
  rw [prodMean]
  simp only [ignoreMean]

#print axioms ofColumnMeans_label
#print axioms replication_mean

end
end Uniform2752.Reader.Prep.Measure.ColumnMatch
