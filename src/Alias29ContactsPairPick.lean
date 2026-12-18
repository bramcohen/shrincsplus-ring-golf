import Alias29ContactsPairSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H]
  (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool)
  (m : Mask) (V : (H → Choice) → (H → Fin (radix b)) → ℚ)

def base (p : Pick H) :=
  ∑ a : Labeling m H, ∑ i : Choices g u b f (role a), ∑ z,
    let r := picked i
    if p=pickBand g r then (∏ j, basePrice (r j) (defer r j)) * V r z else 0

theorem factor (r : H → Choice) (z : H → Fin (radix b)) :
    (∏ j, cost (g j) u b (defer r j) (r j)) * V r z =
      ∑ p, weight g u b p * (if p=pickBand g r then
        (∏ j, basePrice (r j) (defer r j)) * V r z else 0) := by
  simp only [chooseBand,prod_mul_distrib,weight,pickBand,←mul_assoc,mul_ite,mul_zero,sum_ite_eq',
    sum_ite_eq,mem_univ,if_true]

theorem selection :
    jointSum g u b f m defer V = ∑ p, weight g u b p * base g u b f m V p := by
  unfold jointSum base
  simp only [factor g u b V,mul_sum]
  conv_lhs =>
    arg 2;ext a
    arg 2;ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2;ext a
    rw [sum_comm]
  rw [sum_comm]

def panel (x : Bits 4) (F : Local H) (i j : Bool) (p : Pick H) :=
  ∑ d : Mask, base g u b (stencil b x) (needMask i d)
    (quoteWord b d (F (pending d) (paid j d)) g defer) p / (radix b:ℚ)^Fintype.card H

theorem activeMean (F : Local H) (i j : Bool) :
    avg (fun x => linear u b x defer F i j g) =
      ∑ p, weight g u b p * avg (fun x => panel g u b x F i j p) := by
  unfold panel linear advanceFee
  simp_rw [selection,sum_div,mul_div_assoc,avgSeries,avgTimes]
  rw [sum_comm];simp_rw [mul_sum]
#print axioms activeMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
