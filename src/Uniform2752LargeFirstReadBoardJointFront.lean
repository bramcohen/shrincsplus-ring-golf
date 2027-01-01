import Uniform2752LargeFirstReadBoardLiveOrdinary
import Uniform2752LargeFirstReadEdgeRoot

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Large Contacts.Sieve.Small
open Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board
variable {q h r : ℕ} {F N : Type} [DecidableEq F] [DecidableEq N] [Fintype F] [Fintype N]
    {t : Timeline} {c : Change}
variable (k : Fin 3) (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)
local notation "P" => firstPlan q r
local notation "U" => bundles P L z
local notation "X" => Board t c (Markers U) F N h
local notation "A" => liveLists P k w j L z

theorem joint_front (lo : 29 ≤ q) (hiq : q ≤ 45) (b : Bool) (hz : z < 7)
    (en : ∀ xs ∈ L, Enumerated xs)
    (branch : ∀ xs ∈ L, xs ∈ triples ↔ b = true)
    (loc : X → Interval) (marks : ∀ a, loc (mark a) = marked w j a)
    (guard : X → Bool) (dest : ∀ a, (loc a).continued = false → Reads.target w (loc a) (guard a))
    (p : X → ℚ) (H : ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ a, p (mark a) ≤ ((r-earlier w j a : ℕ) : ℚ) / 2048)
    (front : ((upperRef q r (6-k.val-j) b (FirstBooks.K q)).getD z 0 : ℚ) / SCALE ≤ H) :
    Donor.namedHeads U (firstSites U) (firstWeight P k j w 1) p (excess loc) H
      (fun a => headRate (loc a) (rootRate b j (guard a) (loc a).start)) := by
  have valid (xs : List Arc) (hx : xs ∈ A) : Enumerated xs :=
    en _ (live_data k w j L z xs hx).1
  have sub (xs : List Arc) (hx : xs ∈ A) : xs.toFinset ⊆ arcs :=
    fun x h => (valid xs hx).valid x (List.mem_toFinset.mp h)
  cases b
  · simp only [ordinary_rate]
    refine live_ordinary k w j L z lo hiq hz en (fun xs hx h => Bool.false_ne_true ((branch xs hx).mp h))
      loc marks p (fun a => headRate (loc a) (interiorRate (guard a) ((loc a).start-j)))
      (fun a => headRate (loc a) (directRate false (guard a) ((loc a).start-j))) H nn
      (fun _ => headRate_nn _ (interiorRate_nn _ _))
      (fun _ => headRate_nn _ (directRate_nn _ _ _)) cap ?_ ?_ ?_ front
    · exact fun xs hx a => scaled_direct w j (loc a) (guard a) (dest a)
        _ (valid xs hx).minimal (sub xs hx)
    · exact fun a => scaled_large w j (loc a) (guard a) (dest a)
    exact fun a => scaled_small w j (loc a) (guard a) (dest a)
  have tri : L ⊆ triples := fun _ h => (branch _ h).mpr rfl
  refine live_triple k w j L z en tri loc marks p
    (fun a => headRate (loc a) (directRate true (guard a) ((loc a).start-j))) H nn
    (fun _ => headRate_nn _ (directRate_nn _ _ _)) cap ?_ front
  exact fun xs hx a => scaled_triple w j (loc a) (guard a) (dest a) _ (valid xs hx).minimal
    (sub xs hx) (Direct.triple_sub _ (tri (live_data k w j L z xs hx).1))

#print axioms joint_front
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
