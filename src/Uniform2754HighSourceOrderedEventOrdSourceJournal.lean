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

/-- Credit every day spent at the target, including a departure. -/
def journal (k : Fin 3) (r s : Ticket) (f : Value) (n : ℕ) :
    ℕ → Res → List (Fin 4) → ℚ
  | t, x, [] => if onS k r s t then f x (n+1) else f x n
  | t, x, d :: ds => journal k r s f n (t+1)
      (if onS k r s t ∨ resolves k r s t then paid d x else x) ds

theorem quiet_journal (k : Fin 3) (r s : Ticket) (f : Value) (n : ℕ)
    (t : ℕ) (x : Res) (ds : List (Fin 4))
    (ho : ¬ onS k r s t)
    (hq : ∀ u, t ≤ u → u < t+ds.length → ¬ resolves k r s u ∧ ¬ onS k r s (u+1)) :
    journal k r s f n t x ds = f x n := by
  induction ds generalizing t with
  | nil => simp [journal,ho]
  | cons d ds ih =>
    rw [List.length_cons] at hq
    obtain ⟨hm,hn⟩ := hq t le_rfl (by omega)
    rw [journal,if_neg (not_or.mpr ⟨ho,hm⟩)]
    exact ih (t+1) hn (fun u hu hv => hq u (by omega) (by omega))

#print axioms quiet_journal
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
