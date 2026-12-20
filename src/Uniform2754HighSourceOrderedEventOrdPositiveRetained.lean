import Uniform2754HighSourceOrderedEventOrdPositiveRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (r s : ℕ)

/-- Throughout the inert window the helper remains off the target, including
the date immediately following its resolution. -/
theorem reset_stays_off (ho : ∀ y, H y → ¬onS k x y r)
    {y : Ticket} (h : resolved k x H r s y) {d : ℕ} (hd : r < d) (hu : d ≤ s+10) :
    ¬onS k x y d :=
  gap_off k x y (reset_gap k x H r s ho h hd) (by omega)

/-- A real history can keep some of the helpers who reached an alias parent.
In the inert window it has no contacts. Afterwards the negative-history
estimate applies to any exposed off-site event containing all survivors. -/
theorem positive_rates (hx : Exposed k r H) (ho : ∀ y, H y → ¬onS k x y r)
    {t : ℕ} (hr : r < t) (ht : t < 46) (K : Ticket → Prop)
    (lo : ∀ y, afterResolution k x H r s t y → K y)
    (hi : ∀ y, K y → resolved k x H r s y)
    (he : Exposed k t K) (hoff : ∀ y, K y → ¬onS k x y t) :
    Charges k x K t (if t < s+10 then 0 else 1/2048) := by
  by_cases h : t ≤ s+10
  · have eq : K = resolved k x H r s := by
      unfold afterResolution at lo
      rw [if_pos h] at lo
      exact funext fun y => propext ⟨hi y,lo y⟩
    subst K
    split
    next hu =>
      have hz : ∀ P : Ticket → Prop, (∀ y, resolved k x H r s y → ¬P y) →
          probability (fun y => resolved k x H r s y ∧ P y) = 0 := by
        intro P hP
        have e : (fun y => resolved k x H r s y ∧ P y) = fun _ => False :=
          funext fun y => propext (iff_false_intro (fun a => hP y a.1 a.2))
        rw [e]
        simp [probability,Contacts.Masks.ind,avg]
      unfold Charges
      rw [hz _ (fun _ a => (reset_inert k x H r s ho a hr hu).1),
        hz _ (fun _ a => (reset_inert k x H r s ho a hr hu).2)]
      simp
    next hu =>
      have hv := reset_rates k x H r s hx ho hr (by omega) ht
      rwa [afterResolution,if_pos h] at hv
  rw [if_neg (by omega)]
  unfold afterResolution at lo
  rw [if_neg h] at lo
  exact retained_rates k x _ s (resolved_exposed k x H r s hx ho (hr.trans ht))
    (by omega) ht K lo hi he hoff

#print axioms positive_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
