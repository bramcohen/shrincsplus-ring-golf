import Uniform2754HighSourceOrderedEventOrdActualDepart
import Uniform2754HighSourceOrderedEventOrdActualResolve
import Uniform2754HighSourceOrderedEventOrdActualMix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem log_resolved (hr : ranksOnly H)
    {r t : ℕ} (ht : t < 46) (hu : r < t) (h0 : ¬onS k x z r)
    (h1 : ¬onS k x z (r+1)) (hp : resolves k x z r) (hq : quiet k x (r+1) t z)
    (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t (1/2048) := by
  let W := fun y : Ticket => Event.digits x r ≤ Event.digits y r
  let B := fun y => H y ∧ W y
  let C := fun y => H y ∧ ¬W y
  have ew : ranksOnly W := by
    intro y u e
    unfold W Event.digits
    rw [e]
  have hb : ranksOnly B := fun y u e => and_congr (hr y u e) (ew y u e)
  have hc : ranksOnly C := fun y u e => and_congr (hr y u e) (not_congr (ew y u e))
  apply charge_parts k x _ (sameLog k x B z t) (sameLog k x C z t)
  · intro y
    unfold sameLog B C
    by_cases hw : W y <;> simp [hw]
  · exact fun _ h h' => h'.1.2 h.1.2
  · exact log_resolution k x B z hb True (fun _ h => iff_true_intro h.2)
      ht hu h0 h1 hp hq ho
  exact log_resolution k x C z hc False (fun _ h => iff_false_intro h.2)
    ht hu h0 h1 hp hq ho

/-- A recorded history includes every prior resolution and the on-site
status through today. The rank event is arbitrary and may be uninformative.
The inequalities use joint mass, including histories of probability zero. -/
theorem actual_rates (hr : ranksOnly H) {t : ℕ} (ht : t < 46) (ho : ¬onS k x z t) :
    Charges k x (sameLog k x H z t) t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  rcases latest k x z ho with ⟨h0,hq⟩ | ⟨r,hu,h1,hq,hp⟩
  · exact log_fresh k x H z hr ht ho h0 hq
  split
  next hw => exact small_rates k x _ (log_off k x H z ho) hw
  by_cases h0 : onS k x z r
  · exact log_departed k x H z hr ht hu h0 h1 hq ho
  exact log_resolved k x H z hr ht hu h0 h1 (hp.resolve_left h0) hq ho

#print axioms actual_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
