import Uniform2754HighSourceOrderedEventOrdResetLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

def outside (t : ℕ) (s : Ticket) := H s ∧ ¬onS k x s t

theorem half_law {t : ℕ} (h : SiteLaw k H t (1/2048)) (K : Ticket → Prop)
    (sub : ∀ y, K y → H y) (hm : probability H ≤ probability K * 2) :
    SiteLaw k K t (2/2048) := by
  have scale (a b : ℚ) (n : ℕ) (e : a ≤ b*2) :
      a * ((n : ℚ) * (1/2048)) ≤ b * ((n : ℚ) * (2/2048)) := by
    apply le_trans (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n : ℚ) * (1/2048)))
    exact le_of_eq (by ring)
  intro S
  exact le_trans (probMono fun y hy => ⟨sub y hy.1,hy.2⟩)
    ((h S).trans (scale _ _ _ hm))

theorem half_rates {a t : ℕ} (hr : Exposed k a H) (hu : a+11 ≤ t) (ht : t < 46)
    (K : Ticket → Prop) (sub : ∀ y, K y → H y)
    (hm : probability H ≤ probability K * 2) (he : Exposed k t K)
    (ho : ∀ y, K y → ¬onS k x y t) :
    Charges k x K t (1/2048) :=
  off_rates k x K ho (half_law k H (released_law k H hr hu ht.le) K sub hm) he ht

theorem outside_law {t : ℕ} (h : SiteLaw k H t (1/2048)) :
    SiteLaw k (outside k x H t) t (2/2048) := by
  have hs := h {(Event.path k x).site t}
  simp only [mem_singleton,card_singleton,Nat.cast_one,one_mul] at hs
  have he : probability H = probability (outside k x H t) +
      probability (fun s => H s ∧ onS k x s t) := by
    apply prob_parts
    · intro s
      by_cases hp : onS k x s t <;> simp [outside,hp]
    exact fun _ ha hb => ha.2 hb.2
  have hm : probability H ≤ probability (outside k x H t) * 2 := by
    unfold onS at he
    linarith [probNN H]
  exact half_law k H h _ (fun _ h => h.1) hm

theorem late {a t : ℕ} (hr : Exposed k a H) (hu : a+11 ≤ t) (ht : t < 46) :
    Charges k x (outside k x H t) t (1/2048) := by
  apply off_rates k x _ (fun _ h => h.2)
    (outside_law k x H (released_law k H hr hu ht.le)) _ ht
  apply (hr.later (by omega : a ≤ t)).both
  intro i hi n y b hy
  unfold onS
  rw [Wide.start k y i b hi ht.le]
  exact hy

#print axioms half_rates
#print axioms late
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
