import Uniform2754HighSourceOrderedEventOrdActualFiber
import Uniform2754HighSourceOrderedEventOrdActualRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H K : Ticket → Prop)

/-- K can merge histories, as long as it retains complete log classes under H. -/
def logEvent (t : ℕ) : Prop :=
  (∀ y, K y → H y) ∧ ∀ z, K z → ∀ y, sameLog k x H z t y → K y

theorem sublog_eq {t : ℕ} (hk : logEvent k x H K t) {z : Ticket} (hz : K z) :
    sameLog k x K z t = sameLog k x H z t := by
  refine funext fun y => propext ⟨fun h => ⟨hk.1 y h.1,h.2⟩,?_⟩
  exact fun h => ⟨hk.2 z hz y h,h.2⟩

theorem weight_test (P : Ticket → Prop) :
    weight K (fun y => Contacts.Masks.ind (P y)) = probability (fun y => K y ∧ P y) := by
  unfold weight probability
  congr 1
  funext y
  by_cases h : K y <;> simp [h,Contacts.Masks.ind]

theorem weight_const {X : Type} [Fintype X] (K : X → Prop) (c : ℚ) :
    weight K (fun _ => c) = probability K * c := by
  unfold weight probability avg
  rw [div_mul_eq_mul_div,sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : K y <;> simp [h,Contacts.Masks.ind]

theorem coarse_rates (hr : ranksOnly H) {t : ℕ} (ht : t < 46)
    (hk : logEvent k x H K t) (ho : ∀ y, K y → ¬onS k x y t) :
    Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  have lift : ∀ P : Ticket → Prop, ∀ c : ℚ,
      (∀ z, K z → probability (fun y => sameLog k x H z t y ∧ P y) ≤
        probability (sameLog k x H z t) * c) →
      probability (fun y => K y ∧ P y) ≤ probability K * c := by
    intro P c h
    rw [←weight_test,←weight_const]
    apply log_sum k x K (t := t)
    intro z hz
    rw [sublog_eq k x H K hk hz,weight_test,weight_const]
    exact h z hz
  exact ⟨lift _ _ (fun z hz => (actual_rates k x H z hr ht (ho z hz)).1),
    lift _ _ (fun z hz => (actual_rates k x H z hr ht (ho z hz)).2)⟩

#print axioms coarse_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
