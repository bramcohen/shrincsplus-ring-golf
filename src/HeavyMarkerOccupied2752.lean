import HeavyMarkerCoefficients2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

variable {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc) (ys : List Marker)

def marks (e : Pick xs ys ↪ Fin q) :=
  ∀ i, f.marker p t (pickAge xs ys i) (coordX xs ys i) (e i)

theorem marker_eq :
    markerPrice f p t xs ys = ∑ e : Pick xs ys ↪ Fin q, if marks f p t xs ys e then (1:ℚ) else 0 := by
  rw [markerPrice,assignments]
  split
  · rfl
  rename_i ne
  exact (sum_eq_zero fun e _ => (ne (pick_size e)).elim).symm

theorem occupied_all (e : Pick xs ys ↪ Fin q) (h : marks f p t xs ys e)
    (y : Marker) (hy : y ∈ ys) : y ∈ occupied f p t := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  exact mem_filter.mpr ⟨mem_univ _,e (.inr i),h (.inr i)⟩

theorem absent (bad : ¬ ∀ y ∈ ys, y ∈ occupied f p t) : markerPrice f p t xs ys = 0 := by
  rw [marker_eq]
  exact sum_eq_zero fun e _ => if_neg fun h => bad (occupied_all f p t xs ys e h)

def cellsAt (y : Marker) := (part (gaps xs.toFinset) y).card

theorem all_lists (n c : ℕ) :
    routePrice f p t xs n c =
      ∑ ys ∈ lists n (univ : Finset Marker), coefficient (cellsAt xs) c ys * markerPrice f p t xs ys := by
  rw [routePrice,expand]
  apply sum_subset
  · intro us hu
    obtain ⟨len,nd,_⟩ := (spec _ _ _).mp hu
    exact (spec _ _ _).mpr ⟨len,nd,fun _ _ => mem_univ _⟩
  intro us hu bad
  obtain ⟨len,nd,_⟩ := (spec _ _ _).mp hu
  rw [absent f p t xs us (fun h => bad ((spec _ _ _).mpr ⟨len,nd,h⟩)),mul_zero]

end MarkerTerms

#print axioms MarkerTerms.marker_eq
#print axioms MarkerTerms.occupied_all
#print axioms MarkerTerms.absent
#print axioms MarkerTerms.all_lists
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
