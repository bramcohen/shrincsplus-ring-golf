import Uniform2754HighSourceOrderedEventOrdPositiveGap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open DepartedGeo
variable (k : Fin 3) (x y : Ticket) (r : ℕ)

theorem parent_bit {b : Bool} (ho : ¬onS k x y r)
    (he : step ((Event.path k y).site r) b = Sibling (Event.path k x) r) :
    b = Event.turn x r := by
  by_contra hn
  have hb : b = !(Event.turn x r) := by cases b <;> cases h : Event.turn x r <;> simp_all
  rw [hb,sib_eq] at he
  exact ho (step_inj _ he)

theorem resolve_parent (ho : ¬onS k x y r) (hr : resolves k x y r) :
    step ((Event.path k y).site r) (Event.turn x r) = Sibling (Event.path k x) r := by
  rcases hr with h | ⟨h,_⟩
  · rw [site_succ] at h
    rwa [parent_bit k x y r ho h] at h
  rw [sib_eq k y] at h
  rwa [parent_bit k x y r ho h] at h

theorem resolve_gap (ho : ¬onS k x y r) (hr : resolves k x y r) :
    gap k x y (r+1) (if Event.digits x r ≤ Event.digits y r then 2 else 1) := by
  have he := resolve_parent k x y r ho hr
  rw [sib_eq] at he
  obtain ⟨q,hq⟩ := step_eq he
  obtain ⟨p,hp⟩ := off_succ _ _ _ _ (site_succ k y) (site_succ k x) r
  have hy := toNat_le (Event.turn y r)
  have hx := toNat_le (Event.turn x r)
  have hc := not_toNat (Event.turn x r)
  unfold off at hp
  refine ⟨1 - 3 * ((Event.turn x r).toNat : ℤ) + (Event.turn y r).toNat,q+p,?_,?_⟩
  · unfold off
    omega
  split
  · norm_num
    omega
  next hl =>
    have hv := hr.resolve_right (fun a => hl a.2)
    rw [site_succ] at hv
    rw [parent_bit k x y r ho hv]
    cases Event.turn x r <;> norm_num

#print axioms resolve_gap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
