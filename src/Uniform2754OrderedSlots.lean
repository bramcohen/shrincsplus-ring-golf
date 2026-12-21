import Uniform2754OrderedCohorts
import Uniform2754OrderedSkipCover

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Eight ordinary stages and two aligned exits through date 32.
The later batch has nine stages and one aligned exit. -/
abbrev Standard (p : ℕ) :=
  (Fin (if p = 0 then 8 else 9) ⊕ Fin (if p = 0 then 2 else 1)) × Incoming

abbrev Slot (p : ℕ) :=
  Standard p ⊕ (Fin (if p = 0 then 4 else 3) × PartialState × Fin 8)

private theorem slots_total (A B : Type) [Fintype A] [Fintype B]
    (ha : Fintype.card A = 1941840) (hb : Fintype.card B = 661779072)
    (x : Row) : Fintype.card
    (((Fin (if x.1 = 0 then 8 else 9) ⊕ Fin (if x.1 = 0 then 2 else 1)) × A) ⊕
      (Fin (if x.1 = 0 then 4 else 3) × B × Fin 8)) = places x := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ha,hb,places,starts,partials]
  by_cases h : x.1 = 0 <;> simp only [h,↓reduceIte]

theorem slot_card (x : Row) : Fintype.card (Slot x.1) = places x :=
  slots_total Incoming PartialState incoming_card partial_card x

#print axioms slot_card
end
end Uniform2754.PriceBridge.OrderedReserve
