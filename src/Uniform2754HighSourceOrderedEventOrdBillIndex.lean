import Uniform2754HighSourceOrderedEventOrdPackTest
import Uniform2754HighSourceOrderedEventOrdIntegerChecked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

def mask (i : ℕ) : Res := fun d => Raw.marked i d.val

def index : Fin 16 ≃ Res := by
  let f : Fin 16 → Res := fun i => mask i.val
  have hi : Function.Injective f := by
    have he : ∀ i j : Fin 16, (∀ d : Fin 4, mask i.val d = mask j.val d) → i = j :=
      by decide +kernel
    intro i j h
    exact he i j (congrFun h)
  have hc : Fintype.card (Fin 16) = Fintype.card Res := by
    simp [Res]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩)

theorem sum_masks (f : Res → ℕ) :
    ∑ S, f S = ∑ i ∈ range 16, f (mask i) := by
  rw [←Equiv.sum_comp index f,←Fin.sum_univ_eq_sum_range (fun i => f (mask i))]
  rfl

theorem all_masks (P : Res → Prop) (h : ∀ i < 16, P (mask i)) (S : Res) : P S := by
  obtain ⟨i,rfl⟩ := index.surjective S
  exact h _ i.isLt

#print axioms sum_masks
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
