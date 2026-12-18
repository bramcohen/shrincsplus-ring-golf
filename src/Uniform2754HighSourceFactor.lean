import Uniform2754HighSourceCoarse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

theorem chooseMoment {D : Type} [Fintype D] {n : ℕ} (S : Finset (Fin n)) (p c : D → ℚ) :
    (∑ M : Fin n → D, (∏ a, p (M a)) * ∏ a ∈ S, c (M a)) =
      (∑ d, p d)^(n-S.card) * (∑ d, p d * c d)^S.card := by
  let f := fun a d => p d * (if a∈S then c d else 1)
  have mul (M : Fin n → D) :
      (∏ a, p (M a)) * ∏ a ∈ S, c (M a) = ∏ a, f a (M a) := by
    unfold f
    rw [prod_mul_distrib,←prod_filter]
    simp
  simp only [mul]
  rw [←Fintype.prod_sum f,←prod_sdiff (subset_univ S)]
  have off (a : Fin n) (ha : a∈univ \ S) : (∑ d, f a d) = ∑ d, p d := by
    simp [f,(mem_sdiff.mp ha).2]
  have on (a : Fin n) (ha : a∈S) : (∑ d, f a d) = ∑ d, p d*c d := by simp [f,ha]
  rw [prod_congr rfl off,prod_congr rfl on,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

theorem mixMoment {D : Type} [Fintype D] (n j : ℕ) (p c : D → ℚ) :
    (∑ M : Fin n → D, (∏ a, p (M a)) * orderedCost univ (fun a => c (M a)) j) =
      n.descFactorial j * (∑ d, p d)^(n-j) * (∑ d, p d*c d)^j := by
  simp only [orderedCost,subsetCost,mul_sum]
  rw [sum_comm]
  have one (S : Finset (Fin n)) (hs : S∈univ.powersetCard j) :
      (∑ M : Fin n → D, (∏ a, p (M a)) * ((j.factorial:ℚ) * ∏ a ∈ S, c (M a))) =
      (j.factorial:ℚ) * ((∑ d, p d)^(n-j) * (∑ d, p d*c d)^j) := by
    have z := chooseMoment S p c
    rw [(mem_powersetCard.mp hs).2] at z
    rw [←z,mul_sum]
    apply sum_congr rfl
    intro M _
    ring
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring
#print axioms mixMoment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
