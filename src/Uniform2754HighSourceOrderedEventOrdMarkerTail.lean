import Uniform2754HighSourceOrderedEventOrdMarkerQuote

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ) (q m c : ℕ)
  {v w : ℕ → ℚ}

theorem amount_le (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i ≤ 16, v i ≤ w i) :
    amount k b p fee q m c v ≤ amount k b p fee q m c w := by
  intro x n
  by_cases h : 16 ≤ c
  · have hs : safe none (safe p x) = safe p x := by funext i; simp [safe]
    have ht := target_upper k b none q 0 fee hf (le_refl (safe p x)) hn hv n
    simpa only [amount,Plan.price,if_pos h,targetValue,hs] using ht
  let t := freeSlots p q m c
  have ht := target_upper k b p c (t-c) fee hf (le_refl x) hn hv n
  have ha : 0 ≤ Plan.factor ⟨p,x,fee,0,v,q⟩ t := by
    cases p <;> simp [Plan.factor]
    positivity
  simpa only [amount,Plan.price,if_neg h,targetValue,Plan.factor,t] using
    mul_le_mul_of_nonneg_left ht ha

theorem Block.compressed {B U : Block} (h : B.rates.length ≤ 8)
    (he : B.Encloses U) (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i ≤ 16, v i ≤ w i) :
    (B.row p fee).quote k b q m v c ≤ U.weight (amount k b p fee q m c w) := by
  rw [B.quote_eq _ _ _ _ _ _ _ _ h]
  have hw : ∀ i ≤ 16, 0 ≤ w i := fun i hi => (hn i hi).trans (hv i hi)
  exact he.upper (amount_good _ _ _ _ _ _ _ hf hw) (amount_le _ _ _ _ _ _ _ hf hn hv)

#print axioms Block.compressed
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
