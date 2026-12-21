import Uniform2754OrderedDebits
import Uniform2754HighEndpointDebit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.PriceBridge.OrderedReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

private theorem active_pos : ∀ k : Fin 3, ∀ i ∈ range 98, Active k (i+1) →
    0 < (10:ℚ)^6 * npos k * Load.common k.val (i+1) := by decide +kernel

theorem endpoint_pos {D : Fin 3 → ℕ → ℕ} {k : Fin 3} {e : ℕ} (h : AtBy D k e) :
    0 < weightBy D k e := by
  obtain ⟨i,hi,act,rfl⟩ := h
  unfold weightBy
  apply sum_pos'
  · intro j hj
    split
    · unfold Load.common; positivity
    exact le_rfl
  refine ⟨i,mem_range.mpr hi,?_⟩
  rw [if_pos ⟨rfl,act⟩]
  exact mul_pos (active_pos k i (mem_range.mpr hi) act) (by positivity)

variable (proj : Selector) (dropped : Omission)
def coarseBase (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  if 32 ≤ j ∧ j < 36 ∧ (j < 33 ∨ m.val ≤ 3) then endpointPrice k n j m else p k n j m

theorem pool_debit (G : Fin 3 → ℕ → ℕ) (p : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ)
    (price : Link.EndpointPricedDebit proj (exceptions dropped))
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (start : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      ∀ j,j<26 → ∀ m,piece k n j m ≤ p k n j m)
    (shortFine : ∀ k e, AtBy fineDest k e →
      ∀ j,26≤j → j<32 → occurrenceCost (partialAt j 11) k (e+1) ≤ lastF k (e+1) j)
    (other : ∀ k e,AtEndpoint k e → ∀ j,32≤j → j<44 → ∀ m : Fin 9,
      ¬ (j < 36 ∧ (j < 33 ∨ m.val ≤ 3)) → piece k (e+1) j m ≤ p k (e+1) j m)
    (short : ∀ k e,AtEndpoint k e →
      ∀ j,32≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ last k (e+1) j) :
    largeBill (during deepRate) ≤ programFine G (augmented proj dropped (coarseBase p))
      (augmented proj dropped endpointPriceFine) last lastF / 10^6 := by
  refine poolFine G _ _ last lastF gap ?_ ?_ shortFine ?_ short
  · intro k n lo hi a j hj m
    rw [augmented,extra_none _ _ _ _ _ _ (Or.inl hj),add_zero,coarseBase,if_neg (by omega)]
    exact start k n lo hi a j hj m
  · intro k e he j lo hi m
    have hc : Link.Cell k e j m := ⟨Or.inl ⟨he,lo,hi⟩,Or.inl (by omega)⟩
    have h := price.1 k e he (endpoint_pos he).ne' j lo hi m
    by_cases q : proj k (e+1) j m <;>
      simp only [augmented,endpointPriceFine,_root_.Uniform2754.PriceBridge.OrderedReserve.extra,Nat.add_sub_cancel,hc,true_and,q,
        if_true,if_false,not_false_eq_true,not_true_eq_false] at h ⊢ <;> exact h
  intro k e he j lo hi m
  have he' := (atDest k e).mpr he
  by_cases hc : j < 36 ∧ (j < 33 ∨ m.val ≤ 3)
  · have cell : Link.Cell k e j m := ⟨Or.inr ⟨he',lo,hc.1⟩,hc.2⟩
    have h := price.2 k e he' (endpoint_pos he').ne' j lo hc.1 m hc.2
    rw [augmented,coarseBase,if_pos ⟨lo,hc⟩]
    by_cases q : proj k (e+1) j m <;>
      simp only [endpointPrice,_root_.Uniform2754.PriceBridge.OrderedReserve.extra,Nat.add_sub_cancel,cell,true_and,q,
        if_true,if_false,not_false_eq_true,not_true_eq_false] at h ⊢ <;> exact h
  have off : ¬ Link.Cell k e j m := by
    rintro ⟨a|a,b⟩
    · omega
    exact hc ⟨a.2.2,b⟩
  rw [augmented,coarseBase,if_neg (by tauto),_root_.Uniform2754.PriceBridge.OrderedReserve.extra,Nat.add_sub_cancel,
    if_neg (fun h => off h.1),add_zero]
  exact other k e he j lo hi m hc

#print axioms endpoint_pos
#print axioms pool_debit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
