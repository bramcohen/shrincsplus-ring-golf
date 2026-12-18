import Uniform2754OrdinaryWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
def actualFour : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
    ∑ d : Fin 4, occurrenceCost (deepAt (28+d.val)) k (i.val+1)

theorem actual_split :
    smallBill deepRate = tableCost actualFour + tableCost otherLayers := by
  rw [←tablePlus]
  unfold smallBill
  congr 1
  funext k i
  unfold actualFour otherLayers
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,tiny k _ low,add_zero]
  rw [if_neg low,if_neg low]
  let f (j : Fin 44) := occurrenceCost (deepAt j.val) k (i.val+1)
  have e : (∑ d : Fin 4, occurrenceCost (deepAt (28+d.val)) k (i.val+1)) =
      ∑ j ∈ univ.filter covers, f j := by
    refine sum_bij (fun d _ => (⟨28+d.val,by omega⟩ : Fin 44)) ?_ ?_ ?_ ?_
    · intro d _
      exact mem_filter.mpr ⟨mem_univ _, by unfold covers; dsimp; omega⟩
    · intro u _ v _ eq
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val eq)
    · intro j hj
      have h := (mem_filter.mp hj).2
      unfold covers at h
      exact ⟨⟨j.val-28,by omega⟩,mem_univ _,Fin.ext (by dsimp; omega)⟩
    · intro d _
      rfl
  rw [e,sum_filter,←sum_add_distrib]
  unfold deepRate
  apply sum_congr rfl
  intro j _
  by_cases h : covers j <;> simp [h,f]

theorem actual_pooled {X Y : ℚ} (new : tableCost actualFour ≤ X/10^6)
    (rest : tableCost otherLayers ≤ Y/10^6) : smallBill deepRate ≤ (X+Y)/10^6 := by
  rw [actual_split,add_div]
  exact add_le_add new rest
#print axioms actual_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
