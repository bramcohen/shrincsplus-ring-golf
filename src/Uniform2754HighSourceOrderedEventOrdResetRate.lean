import Uniform2754HighSourceOrderedEventOrdResetResolve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem resolved_rate {r t : ℕ} (hr : Exposed k r H)
    (ht : t < 46) (hu : r < t) (h0 : ¬onS k x z r)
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
  have hb : Exposed k r B := hr.both (by
    intro a ha n y b hy
    exact (ew _ _ (Wide.ranks y a b)).mpr hy)
  have hc : Exposed k r C := hr.both (by
    intro a ha n y b hy
    exact (not_congr (ew _ _ (Wide.ranks y a b))).mpr hy)
  apply charge_parts k x _ (sameLog k x B z t) (sameLog k x C z t)
  · intro y
    unfold sameLog B C
    by_cases hw : W y <;> simp [hw]
  · exact fun _ h h' => h'.1.2 h.1.2
  · exact resolution k x B z hb True (fun _ h => iff_true_intro h.2)
      ht hu h0 h1 hp hq ho
  exact resolution k x C z hc False (fun _ h => iff_false_intro h.2)
    ht hu h0 h1 hp hq ho

#print axioms resolved_rate
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
