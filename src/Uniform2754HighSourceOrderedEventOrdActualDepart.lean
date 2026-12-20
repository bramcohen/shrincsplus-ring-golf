import Uniform2754HighSourceOrderedEventOrdActualLast
import Uniform2754HighSourceOrderedEventOrdNegativeDeparture

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem no_charge {t : ℕ} (h : ∀ y, H y → ¬resolves k x y t ∧ ¬onS k x y (t+1)) :
    Charges k x H t (1/2048) := by
  have hz : ∀ P : Ticket → Prop, (∀ y, H y → ¬P y) →
      probability (fun y => H y ∧ P y) = 0 := by
    intro P hp
    have e : (fun y => H y ∧ P y) = fun _ => False :=
      funext fun y => propext (iff_false_intro (fun a => hp y a.1 a.2))
    rw [e]
    simp [probability,Contacts.Masks.ind,avg]
  unfold Charges
  rw [hz _ (fun y a => (h y a).1),hz _ (fun y a => (h y a).2)]
  exact ⟨mul_nonneg (probNN _) (by norm_num),mul_nonneg (probNN _) (by norm_num)⟩

theorem log_departed (hr : ranksOnly H) {r t : ℕ} (ht : t < 46) (hu : r < t)
    (h0 : onS k x z r) (h1 : ¬onS k x z (r+1)) (hq : quiet k x (r+1) t z)
    (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t (1/2048) := by
  let B := sameLog k x H z (r+1)
  have hi : ∀ y, sameLog k x H z t y → B y := fun _ h => log_prefix k x H z h hu
  have hp : ∀ y, B y → onS k x y r ∧ ¬onS k x y (r+1) :=
    fun y h => ⟨(h.2.2 r (by omega)).mpr h0,log_off k x H z h1 y h⟩
  have hi0 : ∀ y, B y → InertRA k x y r :=
    fun y h => departed_inertRA k x (hp y h).1 (hp y h).2
  have he : Exposed k (r+1) B := log_exposed k x H z hr (by omega)
  by_cases hd : t < r+11
  · exact no_charge k x _ (fun y h => hi0 y (hi y h) t hu (by omega))
  have hlo : ∀ y, afterDeparture k x B r t y → sameLog k x H z t y := by
    intro y hy
    have hb : B y := by
      unfold afterDeparture at hy
      split at hy
      · exact hy
      exact hy.1
    apply extend_log k x H z hb _ hq
    intro d hl hdt
    by_cases hw : d ≤ r+10
    · exact hi0 y hb d hl hw
    rw [afterDeparture,if_neg (by omega)] at hy
    exact released_misses k x B (fun y h => (hi0 y h (r+10) (by omega) le_rfl).2)
      hy (by omega) hdt
  by_cases eq : t = r+11
  · have hm : sameLog k x H z t = afterDeparture k x B r t := by
      refine funext fun y => propext ⟨?_,hlo y⟩
      rw [afterDeparture,if_pos eq.le]
      exact hi y
    rw [hm]
    exact departure_rates k x B r he hp eq.ge ht
  rw [show afterDeparture k x B r t = released k x B (r+1) t by
    rw [afterDeparture,if_neg (by omega)]] at hlo
  exact retained_rates k x B (r+1) he (by omega) ht _ hlo hi
    (log_exposed k x H z hr ht.le) (log_off k x H z ho)

#print axioms log_departed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
