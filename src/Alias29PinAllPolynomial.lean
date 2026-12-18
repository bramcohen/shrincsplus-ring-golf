import Alias29PinAllGroup
import Mathlib.Algebra.Polynomial.Coeff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Polynomial
def shapeTerm (P : Prop) (n : ℕ) : Polynomial ℕ :=
  if n=0 ↔ P then monomial n (if n=0 then 1 else endCount n) else 0
theorem shapeProduct (p : Fin 8 → Prop) (n : Fin 8 → ℕ) :
    (∏ i,shapeTerm (p i) (n i)) =
    if ∀ i,n i=0 ↔ p i then monomial (∑ i,n i) (variants n) else 0 := by
  split
  next h =>
    simp only [shapeTerm, h, if_true,variants,← C_mul_X_pow_eq_monomial,prod_mul_distrib,
      ←Finset.prod_pow_eq_pow_sum,←map_prod]
  next h =>
    apply Classical.not_forall.mp at h
    obtain ⟨i,e⟩ := h
    apply prod_eq_zero (mem_univ i)
    unfold shapeTerm
    exact if_neg e
def shapePoly (n : ℕ) := ∑ k ∈ range (n+1),shapeTerm False k
theorem onePoly (n : ℕ) : (∑ k ∈ range (n+1),shapeTerm True k) = 1 := by
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [shapeTerm,monomial_zero_left]
  intro k _ h
  simp [shapeTerm,h]
#print axioms shapeProduct
def miss8 (p : Fin 8 → Prop) := (univ.filter fun i => ¬p i).card
theorem prodShape (p : Fin 8 → Prop) (n : ℕ) :
    (shapePoly n)^miss8 p =
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 8 => range (n+1)),∏ i,shapeTerm (p i) (a i) := by
  rw [← Finset.prod_univ_sum (fun _ : Fin 8 => range (n+1)) (fun i k => shapeTerm (p i) k)]
  unfold miss8
  rw [←prod_const,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : p i
  · simp [h,onePoly]
  simp [h,shapePoly]
def polyPrice (n d : ℕ) := ((shapePoly n)^d).coeff n * n.factorial
theorem sizeEq (R : Ranks H) (k : Bundle8 H) :
    size8 R k = polyPrice (spare k.1 k.2.1 k.2.2).card (miss8 (paid8 k.2.1 R)) := by
  unfold size8 polyPrice shapes8
  rw [prodShape,finsetSum_coeff,sum_filter]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [shapeProduct]
  split_ifs <;> simp_all [coeff_monomial,eq_comm]
#print axioms sizeEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
