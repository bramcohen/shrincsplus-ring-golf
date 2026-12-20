import Uniform2754HighSourceOrderedEventOrdSourcePremium

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem blend {α : Type} (L : (α → ℚ) → ℚ)
    (add : ∀ F G : α → ℚ, L (fun y => F y + G y) = L F + L G)
    (mono : ∀ {F G : α → ℚ}, (∀ y, F y ≤ G y) → L F ≤ L G)
    (v : α → Value) (h : ∀ y, Complementary (v y)) :
    Complementary (fun x n => L (fun y => v y x n)) := by
  have pair (a b c d : ℚ) : a-b ≤ c-d ↔ a+d ≤ c+b := by constructor <;> intro h' <;> linarith
  intro d e he x n
  dsimp only
  rw [pair,← add,← add]
  apply mono
  intro y
  exact (pair _ _ _ _).mp (h y d e he x n)

theorem blend_avg {α : Type} [Fintype α] (v : α → Value)
    (h : ∀ y, Complementary (v y)) :
    Complementary (fun x n => avg (fun y => v y x n)) := by
  apply blend avg _ (fun hfg => avgMono hfg) v h
  intro F G
  unfold avg
  rw [sum_add_distrib,add_div]

#print axioms blend_avg
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
