import Uniform2754HighSourceOrderedEventOrdPinSize

/-! Split off the exact initial layers, and cover the rest by any
binomial moment up to the cutoff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} (D : Finset α) (f : Finset α → ℝ) (K : ℕ)

def tailMass := ∑ U ∈ D.powerset.filter (fun U => K ≤ U.card), f U

theorem finite_tail (hk : 2 ≤ K) :
    (∑ U ∈ D.powerset.filter (fun U => 2 ≤ U.card), f U) =
      (∑ k ∈ Ico 2 K, layerMass D f k) + tailMass D f K := by
  let S := D.powerset.filter (fun U => 2 ≤ U.card)
  have e : S.filter (fun U => ¬U.card < K) = D.powerset.filter (fun U => K ≤ U.card) := by
    ext U
    simp only [S,mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hk.trans h.2⟩,h.2⟩⟩
  rw [← sum_filter_add_sum_filter_not S (fun U => U.card < K) f,e]
  apply congrArg (· + tailMass D f K)
  let T := S.filter (fun U => U.card < K)
  have h (k : ℕ) (h : k ∈ Ico 2 K) : D.powersetCard k = T.filter (fun U => U.card = k) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    ext U
    simp only [T,S,mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨⟨⟨h.1,h.2.symm ▸ hl⟩,h.2.symm ▸ hu⟩,h.2⟩,
      fun h => ⟨h.1.1.1,h.2⟩⟩
  calc
    _ = ∑ k ∈ Ico 2 K, ∑ U ∈ T, if U.card = k then f U else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun U hu => ?_
      have hi := mem_filter.mp hu
      rw [sum_ite_eq,if_pos (mem_Ico.mpr ⟨(mem_filter.mp hi.1).2,hi.2⟩)]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      rw [layerMass,h k hk,← sum_filter]

variable [DecidableEq α]

def pinned (V : Finset α) :=
  ∑ U ∈ D.powerset.filter (fun U => V ⊆ U), f U

def moment (j : ℕ) := ∑ V ∈ D.powersetCard j, pinned D f V

theorem moment_eq (j : ℕ) :
    moment D f j = ∑ U ∈ D.powerset, (Nat.choose U.card j : ℝ) * f U := by
  simp only [moment,pinned,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  have h : (D.powersetCard j).filter (fun V => V ⊆ U) = U.powersetCard j := by
    ext V
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨h.1.trans (mem_powerset.mp hu),h.2⟩,h.1⟩⟩
  rw [← sum_filter,h,sum_const,card_powersetCard,nsmul_eq_mul]

theorem tail_moment (hf : ∀ U, 0 ≤ f U) (j : ℕ) :
    (Nat.choose K j : ℝ) * tailMass D f K ≤ moment D f j := by
  rw [moment_eq,tailMass,mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro U hu
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose j (mem_filter.mp hu).2)) (hf U)
  · exact fun U _ _ => mul_nonneg (Nat.cast_nonneg _) (hf U)

#print axioms finite_tail
#print axioms tail_moment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
