import Uniform2754HighSourceOrderedEventOrdWindowStep
import Uniform2754HighSourceOrderedEventOrdFrontBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem weight_sum {X I : Type} [Fintype X] [Fintype I] (H : X → Prop)
    (f : I → X → ℚ) (p : I → ℚ) :
    VisitBound.weight H (fun y => ∑ i, p i * f i y) =
      ∑ i, p i * VisitBound.weight H (f i) := by
  simp only [←weight_mul]
  unfold VisitBound.weight avg
  rw [←Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : H y <;> simp [h]

theorem step_by_history (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m c : ℕ)
    (v : ℕ → ℚ) (s : B.Slots k b q m c) (F : Population s.n → ℚ)
    (h : ∀ y, jointCell k b s.z y →
      F y ≤ ∑ i, B.mass i * evaluate k b (B.plan q v i) y)
    (value : ℚ) (he : probability (jointCell k b s.z) * value ≤
      VisitBound.weight (jointCell k b s.z) F) : B.MarkerStep k b q m v c value := by
  let f := fun i => evaluate k b (n := s.n) (B.plan q v i)
  let H := jointCell k b s.z
  refine ⟨fun i => VisitBound.weight H (f i) / probability H,?_,?_⟩
  · simp only [←mul_div_assoc,←Finset.sum_div]
    apply (le_div_iff₀' s.positive).mpr
    rw [←weight_sum]
    apply he.trans
    apply avgMono
    intro y
    by_cases hy : jointCell k b s.z y
    · simpa only [H,hy,if_true,f] using h y hy
    simp [H,hy]
  intro a _
  refine ⟨s,?_⟩
  exact (mul_div_cancel₀ _ s.positive.ne').le

#print axioms step_by_history
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
