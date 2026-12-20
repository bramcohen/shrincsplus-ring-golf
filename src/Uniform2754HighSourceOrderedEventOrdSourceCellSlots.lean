import Uniform2754HighSourceOrderedEventOrdWindowSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem inhabited_pos {X : Type} [Fintype X] {H : X → Prop} (x : X) (h : H x) :
    0 < probability H := by
  let _ : Nonempty X := ⟨x⟩
  unfold probability avg
  apply div_pos _ (by positivity)
  apply sum_pos' _ ⟨x,mem_univ _,by simp [Masks.ind,h]⟩
  intro y _
  unfold Masks.ind
  split <;> norm_num

def cellSlots (k : Fin 3) (b : Fin 11) (q m : ℕ) (B : WindowRow)
    {n : ℕ} (z : Population n) (hm : m ≤ 16) (hn : n ≤ q)
    (ha : n + m ≤ q + atCount k (4*b.val) z) (hf : B.phase ≠ none → n = q-m) :
    B.Slots k b q m (clipped k (4*b.val) z) where
  n := n
  z := z
  size := hn
  count := rfl
  away := by unfold clipped; omega
  front := hf
  positive := inhabited_pos z ((jointKey_eq k b z z).mp rfl)

#print axioms cellSlots
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
