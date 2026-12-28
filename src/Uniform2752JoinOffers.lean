import Uniform2752JoinReuse
import Mathlib.Data.Finset.Card

/-! The root's two passes use the same physical child indices. A completed
lazy half-step count r fixes the old rectangle. Recovery can reorder and
replace either pointer list. Skipping the old rectangle still supplies
at least as many distinct offers as recovery alone. -/

namespace Uniform2752.JoinOffers
open Uniform2752.JoinReuse
set_option autoImplicit false

variable (ok : Pair → Bool) (r : ℕ) (L R : List ℕ)

def earlier : List Pair := (List.range r).flatMap (step ok ((r+1)/2) (r/2))

def fresh (p : Pair) : Bool := !(decide (p.1 < (r+1)/2) && decide (p.2 < r/2))

def offers := earlier ok r ++ (rows ok L R).filter (fresh r)

theorem mem_earlier (p : Pair) :
    p ∈ earlier ok r ↔ p.1 < (r+1)/2 ∧ p.2 < r/2 ∧ ok p = true := by
  rw [earlier, rectangle]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,h.1,h.2.1⟩⟩

theorem earlier_nodup : (earlier ok r).Nodup := by
  have e : (r+1)/2 + r/2 = r := by omega
  have h := first_nodup ok ((r+1)/2) (r/2) (earlier ok r).length
  unfold first at h
  rw [e] at h
  exact (List.take_length (l := earlier ok r)) ▸ h

theorem new_iff {p : Pair} (h : p ∈ rows ok L R) :
    fresh r p = true ↔ p ∉ earlier ok r := by
  obtain ⟨x,_,hp⟩ := List.mem_flatMap.mp h
  have e := (List.mem_filter.mp hp).2
  simp [fresh, mem_earlier, e]
  omega

theorem distinct (hl : L.Nodup) (hr : R.Nodup) : (offers ok r L R).Nodup := by
  apply (earlier_nodup ok r).append ((rows_nodup ok hl hr).filter _)
  apply List.disjoint_left.mpr
  intro p old hit
  obtain ⟨h,e⟩ := List.mem_filter.mp hit
  exact (new_iff ok r L R h).mp e old

theorem covers {p : Pair} (h : p ∈ rows ok L R) : p ∈ offers ok r L R := by
  by_cases old : p ∈ earlier ok r
  · exact List.mem_append_left _ old
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,(new_iff ok r L R h).mpr old⟩)

theorem count (hl : L.Nodup) (hr : R.Nodup) :
    (rows ok L R).length ≤ (offers ok r L R).length := by
  rw [← List.toFinset_card_of_nodup (rows_nodup ok hl hr),
    ← List.toFinset_card_of_nodup (distinct ok r L R hl hr)]
  apply Finset.card_le_card
  intro p hp
  exact List.mem_toFinset.mpr (covers ok r L R (List.mem_toFinset.mp hp))

theorem exhaustion (hl : L.Nodup) (hr : R.Nodup) {cap : ℕ}
    (short : (offers ok r L R).length < cap) : (rows ok L R).length < cap :=
  Nat.lt_of_le_of_lt (count ok r L R hl hr) short

#print axioms distinct
#print axioms exhaustion
end Uniform2752.JoinOffers
