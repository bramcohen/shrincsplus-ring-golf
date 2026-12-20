import Uniform2754HighSourceOrderedEventOrdSourceJournal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem journal_skip (u : Fin 3) (r s : Ticket) (f : Value) (n : ℕ)
    (a : ℕ) (x : Res) (ds : List (Fin 4)) (c : ℕ) (hc : c ≤ ds.length)
    (h : ∀ t, a ≤ t → t < a+c → ¬onS u r s t ∧ ¬resolves u r s t) :
    journal u r s f n a x ds = journal u r s f n (a+c) x (ds.drop c) := by
  induction c generalizing ds a with
  | zero => simp
  | succ c ih =>
    cases ds with
    | nil => simp at hc
    | cons d ds =>
      rw [List.length_cons] at hc
      obtain ⟨ho,hr⟩ := h a le_rfl (by omega)
      rw [journal,if_neg (not_or.mpr ⟨ho,hr⟩),List.drop_succ_cons,
        show a+c.succ = a+1+c by omega]
      exact ih _ ds (by omega) (fun t hl ht => h t (by omega) (by omega))

#print axioms journal_skip
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
