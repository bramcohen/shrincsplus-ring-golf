import Alias29ContactsPairInnerFormula
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset PhysicalRanks Contacts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

theorem innerRange (k r : ℕ) (d : Bool) : innerCell k r d ≤ 1 := by
  let K := Fin k
  let H := Fin r
  let w : (K ⊕ H) ⊕ Unit → Site → ℚ :=
    Sum.elim (fun j => fill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j))
      (fun _ s => if s=pairSite 0 d false then 1 else 0)
  have pos (j) (x : Site × Column) : 0 ≤ draws w j x := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    cases j with
    | inl j =>
      exact (validFill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j)
        (by cases j <;> norm_num [PhysicalRanks.centered]) (by cases j <;> norm_num [PhysicalRanks.edge])
        (by cases j <;> norm_num [PhysicalRanks.centered,PhysicalRanks.edge])).pos _
    | inr => simp only [w,Sum.elim_inr];split <;> norm_num
  have unit (j) : ∑ x, draws w j x=1 := by
    rw [draws,drawSum]
    cases j with
    | inl => exact fillSum ..
    | inr => simp [w]
  have paid (t : Column) (m : Masks.Mask) (j : K ⊕ H) :
      (∑ x, draws w (.inl j) x * Masks.silent (decode (.inl j : (K ⊕ H) ⊕ Unit) x)
          (realize 0 t) m) =
      PhysicalRanks.price (oneKey t m) (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j) := by
    rw [←onePrice 0]
    have e := Masks.one realize (fun _ _ => rfl) (realize 0 t) m
      (fill 0 (PhysicalRanks.centered K H j) (PhysicalRanks.edge K (fun _ => 1) j)) (PhysicalRanks.edge K (fun _ => 1) j) (fillFlat ..)
    simpa only [draws,w,Sum.elim_inl,decode,show (realize 0 t).x=0 from rfl,fillCenter] using e
  have eq : moment 0 w 1 = innerCell k r d := by
    unfold moment
    simp only [pow_one]
    rw [Masks.firstMoment,innerCell]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro m _
    rw [Fintype.prod_sum_type]
    simp only [paid,basisCost,K,H,Fintype.card_fin,Fintype.prod_unique]
    rw [←exactAvoid 0 d false i m]
    rfl
  rw [←eq]
  have total : ∑ t : Sample ((K ⊕ H) ⊕ Unit), ∏ h, draws w h (t h) = 1 := by
    rw [←Fintype.prod_sum (draws w)]
    simp [unit]
  apply le_trans _ total.le
  unfold moment Masks.average
  apply sum_le_sum
  intro t _
  simp only [pow_one]
  exact mul_le_of_le_one_right (prod_nonneg (fun h _ => pos _ _)) (fractionLe 0 t)
#print axioms innerRange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
