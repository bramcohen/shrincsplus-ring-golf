import Uniform2752LargeFirstUnusedBits
import Mathlib.Tactic.FinCases
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

def suffix (r : Fin 5) (a b : Fin 4 → Bool) : Prop :=
  ∀ j : Fin 4, r.val ≤ j.val → a j = b j

def tailSet (r : Fin 5) := univ.filter fun j : Fin 4 => r.val ≤ j.val

theorem tail_size (r : Fin 5) : (tailSet r).card = 4-r.val := by
  fin_cases r <;> decide

theorem prefix_count {n : ℕ} (r : Fin 5) (d : Draw n) (w : Fin 4 → Bool) :
    (univ.filter fun u => (padDraw r u d).2 = w).card =
      if suffix r d.2 w then 2^(4-r.val) else 0 := by
  by_cases h : suffix r d.2 w
  · rw [if_pos h]
    let put (a : ↥(tailSet r) → Bool) (j : Fin 4) : Bool :=
      if hj : j ∈ tailSet r then a ⟨j,hj⟩ else xor (w j) (d.2 j)
    have inj : Function.Injective put := by
      intro a b he
      funext j
      simpa only [put,dif_pos j.property] using congrFun he j.val
    have im : (univ.filter fun u => (padDraw r u d).2 = w) = univ.image put := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro eq
        refine ⟨fun j => u j.val,funext fun j => ?_⟩
        by_cases hj : r.val ≤ j.val
        · have hj' : j ∈ tailSet r := mem_filter.mpr ⟨mem_univ _,hj⟩
          simp only [put,dif_pos hj']
        have hj' : j ∉ tailSet r := fun h => hj (mem_filter.mp h).2
        have e : xor (u j) (d.2 j) = w j := by
          simpa only [padDraw,if_pos (Nat.lt_of_not_ge hj)] using congrFun eq j
        simp only [put,dif_neg hj']
        rw [← e]
        cases u j <;> cases d.2 j <;> rfl
      · rintro ⟨a,rfl⟩
        funext j
        by_cases hj : r.val ≤ j.val
        · simpa only [padDraw,if_neg (Nat.not_lt.mpr hj)] using h j hj
        have hj' : j ∉ tailSet r := fun h => hj (mem_filter.mp h).2
        simp only [padDraw,if_pos (Nat.lt_of_not_ge hj),put,dif_neg hj']
        cases w j <;> cases d.2 j <;> rfl
    rw [im,card_image_of_injective _ inj,card_univ,Fintype.card_fun,
      Fintype.card_coe,Fintype.card_bool,tail_size]
  rw [if_neg h,card_eq_zero]
  refine eq_empty_of_forall_notMem fun u hu => h ?_
  intro j hj
  simpa only [padDraw,if_neg (Nat.not_lt.mpr hj)] using congrFun (mem_filter.mp hu).2 j

end Rank
#print axioms Rank.prefix_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
