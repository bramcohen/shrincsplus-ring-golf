import Uniform2754HighSourceOrderedEventOrdResetRegion
import Uniform2754HighSourceOrderedEventOrdResetRecent
import Uniform2754HighSourceOrderedEventOrdResetEleven
import Uniform2754HighSourceOrderedEventOrdResetTile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- The history is recorded through the observation at t, before the next
turn. A possible earlier contact can double the rate on a negative log. -/
def Cases (a t : ℕ) : Prop :=
  let K := sameLog k x H z t
  (a+12 ≤ t ∧ Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048)) ∨
  (seen k x z a t ∧ Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048)) ∨
  (t = a+11 ∧ Charges k x K t (1/1024)) ∨
  (t ≤ a+10 ∧
    (Charges k x K t (1 / 2^(t-a+1)) ∨
      ((∃ y, H y ∧ ¬quiet k x a t y) ∧ Charges k x K t (2 / 2^(t-a+1)))))

theorem observed {j d t : ℕ} {v : ℤ} (hd : d ≤ 6) (hl : 0 ≤ v) (hv : v ≤ 2^d)
    (hu : j+1+d ≤ t) (ht : t < 46) (ho : ¬onS k x z t) :
    Cases k x (occupied k x j (d,v)) z (j+1+d) t := by
  have hr : Exposed k (j+1+d) (occupied k x j (d,v)) :=
    pin k x j (d,v) (by dsimp; omega)
  have hp := region k x (j := j) hd hl hv
  by_cases h : j+1+d+12 ≤ t
  · exact Or.inl ⟨h,tile k x z hd hl hv h ht ho⟩
  right
  by_cases hs : seen k x z (j+1+d) t
  · exact Or.inl ⟨hs,after_seen k x _ z hr ht ho hs⟩
  right
  have hq := unseen_quiet k x z hs ho
  by_cases he : t = j+1+d+11
  · exact Or.inl ⟨he,eleven k x _ z hr he ht ho hq hp⟩
  refine Or.inr ⟨by omega,?_⟩
  by_cases hh : ∀ y, occupied k x j (d,v) y → quiet k x (j+1+d) t y
  · exact Or.inl (untouched k x _ z hr hu ht (by omega) ho hq hh)
  push Not at hh
  have hl' : j+1+d < t := by
    obtain ⟨y,_,hn⟩ := hh
    by_contra! hn'
    exact hn (fun i hi hu => by omega)
  exact Or.inr ⟨hh,recent k x _ z hr hl' ht (by omega) ho hq hp⟩

#print axioms observed
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
