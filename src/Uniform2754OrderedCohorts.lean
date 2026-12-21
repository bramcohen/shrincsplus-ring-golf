import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Four cohort counts with at most 28 qualifiers in total. -/
abbrev Cohorts := Σ k : Fin 29, Σ x : Fin (29-k.val),
  Σ r : Fin (29-k.val-x.val), Fin (29-k.val-x.val-r.val)

abbrev Incoming := Bool × Fin 27 × Cohorts

/-- Split the activations by half, record the merged cohort and allow
one extra survivor for the artificial center. -/
abbrev PartialCohorts := Σ k : Fin 29, Σ x : Fin (29-k.val),
  Σ r : Fin (29-k.val-x.val), Fin (r.val+1) × Fin (29-k.val-x.val) × Fin (r.val+k.val+2)

abbrev PartialState := Bool × Fin 27 × PartialCohorts

def ordinaryAt (k : ℕ) := ∑ x ∈ range (29-k), ∑ r ∈ range (29-k-x), (29-k-x-r)
def partialAt (k : ℕ) := ∑ x ∈ range (29-k), ∑ r ∈ range (29-k-x),
  (r+1) * ((29-k-x) * (r+k+2))

theorem ordinary_eq : Fintype.card Cohorts = ∑ k ∈ range 29, ordinaryAt k := by
  simp only [Cohorts,Fintype.card_sigma,Fintype.card_fin,ordinaryAt]
  simp only [←Fin.sum_univ_eq_sum_range]

theorem partial_eq : Fintype.card PartialCohorts = ∑ k ∈ range 29, partialAt k := by
  simp only [PartialCohorts,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod,partialAt]
  simp only [←Fin.sum_univ_eq_sum_range]

private theorem ordinary_sum : ∑ k ∈ range 29, ordinaryAt k = 35960 := by decide +kernel
private theorem partial_sum : ∑ k ∈ range 29, partialAt k = 12255168 := by decide +kernel

theorem incoming_card : Fintype.card Incoming = 1941840 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    ordinary_eq,ordinary_sum]

theorem partial_card : Fintype.card PartialState = 661779072 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    partial_eq,partial_sum]

#print axioms incoming_card
#print axioms partial_card
end
end Uniform2754.PriceBridge.OrderedReserve
