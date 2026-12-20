import Uniform2754HighSourceOrderedEventOrdFrontPrices
import Uniform2754HighSourceOrderedEventOrdIncreasingPreserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Fin 4)

theorem back_le {F G : Res → Bool → ℚ} (h : ∀ m c, F m c ≤ G m c) (n : ℕ) :
    ∀ m c, backward k a pat F n m c ≤ backward k a pat G n m c := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    intro m c
    have hs := fun b c => ih (Function.update m d b) c
    cases c
    · exact away_mono k (a+d.val) (hs false false) (hs true false) (hs false true)
    exact div_le_div_of_nonneg_right (add_le_add (hs true false) (hs (pat d) true))
      (by norm_num)

theorem frontBack_le {F G : Res → Bool → ℚ} (h : ∀ m c, F m c ≤ G m c) (n : ℕ) :
    ∀ m c, frontBack k a pat p F n m c ≤ frontBack k a pat p G n m c := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    intro m c
    have hs := fun b c => ih (Function.update m d b) c
    cases c
    · let W := fun (U : Res → Bool → ℚ) =>
        if d = p then frontBack k a pat p U n (Function.update m d false) false
        else frontBack k a pat p U n (Function.update m d true) false
      have he : W F ≤ W G := by
        unfold W
        split
        · exact hs false false
        exact hs true false
      exact away_mono k (a+d.val) (hs false false) he (hs false true)
    exact div_le_div_of_nonneg_right (add_le_add (hs true false) (hs (pat d) true))
      (by norm_num)

#print axioms frontBack_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
