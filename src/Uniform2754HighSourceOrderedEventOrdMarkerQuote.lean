import Uniform2754HighSourceOrderedEventOrdMarkerMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker.Block
variable (B : Block) (p : Phase) (fee : Fin 4 → ℚ)
  (k : Fin 3) (b : Fin 11) (q m : ℕ) (v : ℕ → ℚ) (c : ℕ)

theorem mass_nn : ∀ a, 0 ≤ (B.row p fee).mass a :=
  (B.expansion p fee (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => rfl)).nn

theorem quote_eq (h : B.rates.length ≤ 8) :
    (B.row p fee).quote k b q m v c = B.weight (amount k b p fee q m c v) := by
  symm
  refine (B.expansion p fee (fun a => (B.row p fee).padded k b q m v a c)
    (amount k b p fee q m c v) ?_).sum
  intro x n hn
  simp only [WindowRow.padded,WindowRow.plan,row,pick,min_eq_right (hn.trans h)]
  rfl

theorem upper_quote {U : Block} (h : B.rates.length ≤ 8)
    (hU : U.rates.length ≤ 8) (he : B.Encloses U)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ v i) :
    (B.row p fee).quote k b q m v c ≤ (U.row p fee).quote k b q m v c := by
  rw [quote_eq _ _ _ _ _ _ _ _ _ h,quote_eq _ _ _ _ _ _ _ _ _ hU]
  exact he.upper (amount_good _ _ _ _ _ _ _ hf hn) le_rfl

#print axioms upper_quote
end Marker.Block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
