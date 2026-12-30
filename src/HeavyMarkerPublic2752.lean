import HeavyMarkerOccupied2752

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

variable {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)

def interior (n : ℕ) :=
  (lists n (univ : Finset Marker)).filter fun ys => ∀ y ∈ ys, inside y

theorem keep_inside (xs : List Arc) (n c : ℕ) :
    routePrice f p t xs n c =
      ∑ ys ∈ interior n, coefficient (cellsAt xs) c ys * markerPrice f p t xs ys := by
  rw [all_lists]
  symm
  refine sum_subset (filter_subset _ _) fun ys hy bad => ?_
  have z : coefficient (cellsAt xs) c ys = 0 := by
    by_contra ne
    have h := positive (cellsAt xs) c ys ((nonneg _ _ _).lt_of_ne ne.symm)
    apply bad
    refine mem_filter.mpr ⟨hy,fun y m => ?_⟩
    by_contra out
    have a := h y m
    simp [cellsAt,part,out] at a
  rw [z,zero_mul]

abbrev Term (q : ℕ) := Σ xs : List Arc, Σ ys : List Marker, Pick xs ys ↪ Fin q

def terms (q : ℕ) (D : Finset (List Arc)) (n : List Arc → ℕ) : Finset (Term q) :=
  D.sigma fun xs => (interior (n xs)).sigma fun ys => (univ : Finset (Pick xs ys ↪ Fin q))

def amount (c : List Arc → ℕ) (z : Term q) := coefficient (cellsAt z.1) (c z.1) z.2.1

def passes (z : Term q) := marks f p t z.1 z.2.1 z.2.2

theorem amount_nn (c : List Arc → ℕ) (z : Term q) : 0 ≤ amount c z := nonneg _ _ _

theorem public_sum (D : Finset (List Arc)) (n c : List Arc → ℕ) :
    (∑ xs ∈ D, routePrice f p t xs (n xs) (c xs)) =
      ∑ z ∈ terms q D n, if passes f p t z then amount c z else 0 := by
  rw [terms,Finset.sum_sigma]
  refine sum_congr rfl fun xs _ => ?_
  rw [keep_inside,Finset.sum_sigma]
  refine sum_congr rfl fun ys _ => ?_
  rw [marker_eq,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [passes,amount,mul_ite,mul_one,mul_zero]

end MarkerTerms

#print axioms MarkerTerms.keep_inside
#print axioms MarkerTerms.amount_nn
#print axioms MarkerTerms.public_sum
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
