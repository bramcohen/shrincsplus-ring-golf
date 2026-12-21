import Uniform2754LatePrefixRankPrice
import Uniform2754LateCensusDpPrice

/-! Average the per-target lane products over the ticket alphabet. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset Alive.RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def fractionAt (b z : ℕ) (S : Finset (Fin 4)) : ℚ :=
  if hz : z < Paths.radix b then
    ((below (digitTest b) ⟨z,hz⟩ S).card : ℚ) / Paths.radix b
  else 1

theorem fraction_empty (b z : ℕ) : fractionAt b z ∅ = 1 := by
  unfold fractionAt
  split
  · have nz : (Paths.radix b : ℚ) ≠ 0 := by exact_mod_cast (Paths.limits b).1.ne'
    simp [below,nz]
  · rfl

def rankWeight (b _z : ℕ) : ℚ := 1 / Paths.radix b

theorem alphabet_price {n : ℕ} (b : ℕ) (mask : Fin n → Finset (Fin 4)) (R E : Finset (Fin 4)) :
    (∑ D ∈ R.powerset, (-1 : ℚ)^D.card *
      ((List.range (Paths.radix b)).map fun z => rankWeight b z *
        ∏ i, fractionAt b z (mask i ∩ (D ∪ E))).sum) =
      Alive.RankMask.price (digitTest b) mask R E := by
  have row (D : Finset (Fin 4)) :
      ((List.range (Paths.radix b)).map fun z => rankWeight b z *
        ∏ i, fractionAt b z (mask i ∩ (D ∪ E))).sum =
      ∑ z : Fin (Paths.radix b), (1 / (Paths.radix b : ℚ)) *
        ∏ i, ((below (digitTest b) z (mask i ∩ (D ∪ E))).card : ℚ) / Paths.radix b := by
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      ←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro z _
    simp only [rankWeight,fractionAt,dif_pos z.isLt,Fin.eta]
  simp_rw [row]
  rw [price_eq,avg,Fintype.card_fin]
  simp only [mul_sum]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro z _
  rw [Alive.RankMask.factors,Fintype.card_fin,Finset.sum_div]
  apply sum_congr rfl
  intro D _
  ring

#print axioms fraction_empty
#print axioms alphabet_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
