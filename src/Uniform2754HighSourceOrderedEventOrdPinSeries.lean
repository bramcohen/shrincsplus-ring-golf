import Uniform2754HighSourceOrderedEventOrdPinSize

/-! Separate the two initial layers and shift the remaining sum
back two indices. The argument works for a finite rectangle. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} (D : Finset α) (f : Finset α → ℝ)

theorem sum_layers :
    (∑ U ∈ D.powerset.filter (fun U => 2 ≤ U.card), f U) =
      ∑ k ∈ range (D.card-1), layerMass D f (k+2) := by
  let S := D.powerset.filter (fun U => 2 ≤ U.card)
  have hk (k : ℕ) : D.powersetCard (k+2) = S.filter (fun U => U.card-2 = k) := by
    ext U
    simp only [S,mem_powersetCard,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,h⟩
      exact ⟨⟨hs,by omega⟩,by omega⟩
    · rintro ⟨⟨hs,h⟩,ht⟩
      exact ⟨hs,by omega⟩
  simp only [layerMass,hk,sum_filter (s := S)]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  obtain ⟨hs,ht⟩ := mem_filter.mp hu
  have hc := card_le_card (mem_powerset.mp hs)
  rw [sum_ite_eq,if_pos (mem_range.mpr (by omega))]

theorem series_bound {σ C : ℝ} (hs : 0 ≤ σ)
    (ht : TwoStep D f σ) (h3 : 0 ≤ layerMass D f 3) (hc : 0 ≤ C)
    (start : layerMass D f 2 + layerMass D f 3 ≤ (1-σ)*C) :
    (∑ U ∈ D.powerset.filter (fun U => 2 ≤ U.card), f U) ≤ C := by
  rw [sum_layers]
  suffices ∀ n : ℕ, n ≤ D.card-1 → (∑ k ∈ range n, layerMass D f (k+2)) ≤ C from
    this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => simpa using hc
    | 1 =>
      simp only [sum_range_one,zero_add]
      nlinarith
    | n+2 =>
      rw [sum_range_succ',sum_range_succ']
      have hi := ih n (by omega) (by omega)
      have hh : (∑ k ∈ range n, layerMass D f (k+1+1+2)) ≤ σ*C := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hi hs)
        rw [mul_sum]
        exact sum_le_sum fun k hk => ht (k+2) (by omega) (by have := mem_range.mp hk; omega)
      simp only [zero_add,Nat.reduceAdd]
      linarith

#print axioms series_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
