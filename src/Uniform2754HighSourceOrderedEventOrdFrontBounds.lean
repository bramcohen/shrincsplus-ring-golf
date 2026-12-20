import Uniform2754HighSourceOrderedEventOrdFrontRow
import Uniform2754HighSourceOrderedEventOrdBellmanValue

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Fin 4) (V : Table)

structure FrontRows : Prop where
  nn : ∀ i ≤ 4, ∀ m c, 0 ≤ V i m c
  hit : ∀ d m, let W := nextValue V d m
               if d = p then W true false ≤ W false false else W false false ≤ W true false
  entry : ∀ d m, p ≤ d → nextValue V d m false false ≤ nextValue V d m false true
  away : ∀ (d : Fin 4) m,
    let W := nextValue V d m
    frontRow p d (dailyRate k (a+d.val)) (W false false) (W true false) (W false true)
      ≤ V d.val m false
  here : ∀ (d : Fin 4) m,
    (nextValue V d m true false + nextValue V d m (pat d) true)/2 ≤ V d.val m true

theorem upper_parts (K : Ticket → Prop) (F : Ticket → ℚ) (P Q : Ticket → Prop)
    (b r s f : ℚ)
    (hr : probability (fun y => K y ∧ P y) ≤ probability K * (2*f))
    (hs : probability (fun y => K y ∧ Q y) ≤ probability K * f)
    (he : ∀ y, K y → F y = b + (if P y then r-b else 0) + (if Q y then s-b else 0)) :
    weight K F ≤ probability K * ((1-3*f)*b + 2*f*max b r + f*max b s) := by
  let G := fun y => b + (if P y then max b r-b else 0) + (if Q y then max b s-b else 0)
  apply le_trans _ (price_parts K G P Q b (max b r) (max b s) f hr hs
    (le_max_left _ _) (le_max_left _ _) (fun _ _ => rfl))
  apply avgMono
  intro y
  by_cases h : K y
  · simp only [h,ite_true,he y h,G]
    apply add_le_add
    · apply add_le_add le_rfl
      split
      · exact sub_le_sub (le_max_right _ _) le_rfl
      exact le_rfl
    split
    · exact sub_le_sub (le_max_right _ _) le_rfl
    exact le_rfl
  simp [h]

#print axioms upper_parts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
