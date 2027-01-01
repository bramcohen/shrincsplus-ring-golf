import Uniform2752LargeFirstPaidRoutes
import Uniform2752LargeFirstAllocation

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch BoundaryFrame Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def routeDates (w : Path) (j : ℕ) (M : Fin 11 → Miss) (xs : List Arc) :=
  paidDates j M (selectedChange w j xs false)

theorem route_live (w : Path) (j : ℕ) (M : Fin 11 → Miss) (xs : List Arc) :
    ∀ s ∈ routeDates w j M xs, s < 44 :=
  fun _ hs => mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1

def routeLabels (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) : ℚ :=
  if summaryTests k j t a r M then
    ∑ xs ∈ routes with triple xs = b,
      let w := Event.path k r
      let D := routeDates w j M xs
      ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
        if realizes (Event.tapes k a) (footprint w D m) f then
          pickCost D K T m * singleRoute P k j a r xs else 0
  else 0

theorem byRoute_labels (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) (M : Fin 11 → Miss) (K : Consts) (T : ℕ → Terms) :
    byRoute P k j b t a r M K T (fun _ => false) ≤
      routeLabels P k j b t a r M K T := by
  unfold byRoute routeLabels
  split
  · refine sum_le_sum fun xs _ => ?_
    dsimp only [routeDates]
    rw [sum_filter]
    refine sum_le_sum fun m _ => ?_
    apply label_sum
    exact mul_nonneg (prod_nonneg fun _ _ => pricePick_nonneg K _ _)
      (singleRoute0 P k j a r xs)
  exact le_rfl

end Refresh
namespace BoundaryFrame
open Contacts Contacts.Sieve.Large

theorem selected_free_iff (w : Path) (j : ℕ) (xs : List Arc) (exit : Bool) (s : ℕ) :
    selectedChange w j xs exit = .free s ↔
      nearTag xs ≠ 0 ∧ scan (bit w j) (nearTag xs) j = .free s := by
  by_cases zero : nearTag xs = 0
  · simp [selectedChange,zero]
  rw [selectedChange,if_neg zero,and_iff_right zero]
  refine ⟨?_,free_case exit s⟩
  intro h
  have eq : ∀ a < nearTag xs,
      withExit w j (nearTag xs) exit (j+1+a) = bit w j (j+1+a) := by
    intro a ha
    simp [withExit,Nat.ne_of_lt ha]
  exact free_congr s _ _ _ _ eq h

end BoundaryFrame
namespace Refresh
open Contacts BoundaryFrame Contacts.Sieve.Large

/-- Only the free slot changes the set of dates. The exit bit
will be read later, when pricing arrivals. -/
theorem paid_exit (w : Path) (j : ℕ) (M : Fin 11 → Miss) (xs : List Arc) (exit : Bool) :
    paidDates j M (selectedChange w j xs exit) = routeDates w j M xs := by
  ext s
  simp only [routeDates,paidDates,mem_filter,ne_eq,selected_free_iff]

end Refresh
#print axioms Refresh.route_live
#print axioms Refresh.byRoute_labels
#print axioms Refresh.paid_exit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
