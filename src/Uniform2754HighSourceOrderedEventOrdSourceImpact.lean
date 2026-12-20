import Uniform2754HighSourceOrderedEventOrdSourcePremium
import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem weight_add {X : Type} [Fintype X] (H : X → Prop) (f g : X → ℚ) :
    weight H (fun s => f s + g s) = weight H f + weight H g := by
  unfold weight avg
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro s _
  by_cases h : H s <;> simp [h]

theorem weight_branch (H P : Ticket → Prop) (f : Ticket → ℚ) :
    weight H (fun s => if P s then f s else 0) = weight (fun s => H s ∧ P s) f := by
  unfold weight
  apply congrArg avg
  funext s
  by_cases h : H s <;> simp [h]

def impact (f : Value) (x : Res) (n : ℕ)
    (P A : Fin 4 → Ticket → Prop) (C : Fin 4 → List (Fin 4) → Ticket → ℚ) (s : Ticket) :
    List (Fin 4) → ℚ
  | [] => 0
  | d :: ds => ((if P d s then f (paid d x) n - f x n else 0) +
      (if A d s then C d ds s else 0)) + impact f x n P A C s ds

#print axioms weight_add
#print axioms weight_branch
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
