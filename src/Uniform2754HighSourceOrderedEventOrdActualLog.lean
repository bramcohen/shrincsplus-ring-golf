import Uniform2754HighSourceOrderedEventOrdNegativeStart

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

def sameLog (t : ℕ) (y : Ticket) : Prop :=
  H y ∧ (∀ d < t, resolves k x y d ↔ resolves k x z d) ∧
    ∀ d ≤ t, onS k x y d ↔ onS k x z d

theorem log_exposed (hr : ranksOnly H) {t : ℕ} (ht : t ≤ 46) :
    Exposed k t (sameLog k x H z t) := by
  rintro a ha n y b ⟨hy,hres,hon⟩
  refine ⟨(hr _ _ (Wide.ranks y a b)).mpr hy,?_,?_⟩
  · exact fun d hd => (resolves_replace k x y a b d (hd.trans_le ha)
      (hd.trans_le ht)).trans (hres d hd)
  intro d hd
  unfold onS
  rw [Wide.start k y a b (hd.trans ha) (hd.trans ht)]
  exact hon d hd

theorem log_prefix {t d : ℕ} {y : Ticket} (h : sameLog k x H z t y) (hd : d ≤ t) :
    sameLog k x H z d y :=
  ⟨h.1, fun i hi => h.2.1 i (hi.trans_le hd),fun i hi => h.2.2 i (hi.trans hd)⟩

def quiet (a t : ℕ) (y : Ticket) : Prop :=
  ∀ d, a ≤ d → d < t → ¬resolves k x y d ∧ ¬onS k x y (d+1)

theorem extend_log {t a : ℕ} {y : Ticket} (h : sameLog k x H z a y)
    (hy : quiet k x a t y) (hz : quiet k x a t z) : sameLog k x H z t y := by
  refine ⟨h.1,?_,?_⟩
  · intro d hd
    rcases lt_or_ge d a with hu|hu
    · exact h.2.1 d hu
    exact iff_of_false (hy d hu hd).1 (hz d hu hd).1
  intro d hd
  rcases le_or_gt d a with hu|hu
  · exact h.2.2 d hu
  cases d with
  | zero => omega
  | succ d => exact iff_of_false (hy d (by omega) hd).2 (hz d (by omega) hd).2

theorem log_off {t : ℕ} (ho : ¬onS k x z t) (y : Ticket) (h : sameLog k x H z t y) :
    ¬onS k x y t := fun a => ho ((h.2.2 t le_rfl).mp a)

#print axioms log_exposed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
