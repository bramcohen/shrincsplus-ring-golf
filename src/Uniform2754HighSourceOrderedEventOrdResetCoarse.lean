import Uniform2754HighSourceOrderedEventOrdResetAfter
import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- A union of full history classes, each with a positive observation. -/
theorem combined {a t : ℕ} (hr : Exposed k a H) (ht : t < 46)
    (K : Ticket → Prop) (hk : logEvent k x H K t)
    (ho : ∀ y, K y → ¬onS k x y t) (hp : ∀ y, K y → seen k x y a t) :
    Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  have lift (P : Ticket → Prop) (c : ℚ)
      (h : ∀ z, K z → probability (fun y => sameLog k x H z t y ∧ P y) ≤
        probability (sameLog k x H z t) * c) :
      probability (fun y => K y ∧ P y) ≤ probability K * c := by
    rw [←weight_test,←weight_const]
    apply log_sum k x K (t := t)
    intro z hz
    rw [sublog_eq k x H K hk hz,weight_test,weight_const]
    exact h z hz
  have pay := fun z hz => after_seen k x H z hr ht (ho z hz) (hp z hz)
  exact ⟨lift _ _ (fun z hz => (pay z hz).1),lift _ _ (fun z hz => (pay z hz).2)⟩

theorem pinned {t : ℕ} (ht : t < 46) (j : ℕ) (d : Cover.Tile) (hd : j+1+d.1 ≤ t)
    (K : Ticket → Prop) (hk : logEvent k x (occupied k x j d) K t)
    (ho : ∀ y, K y → ¬onS k x y t) (hp : ∀ y, K y → seen k x y (j+1+d.1) t) :
    Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) :=
  combined k x _ (pin k x j d (hd.trans ht.le)) ht K hk ho hp

#print axioms pinned
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
