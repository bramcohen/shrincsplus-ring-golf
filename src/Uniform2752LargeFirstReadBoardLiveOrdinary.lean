import Uniform2752LargeFirstReadBoardLiveTriple
import Uniform2752LargeFirstReadRouteOrdinary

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
variable {h r : ℕ} {F N : Type} [DecidableEq F] [DecidableEq N] [Fintype F] [Fintype N]
    {t : Timeline} {c : Change}
variable (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)
local notation "P" => firstPlan 29 r
local notation "U" => bundles P L z
local notation "X" => Board t c (Markers U) F N h
local notation "A" => liveLists P w j L z

theorem live_ordinary (hz : z < 7) (en : ∀ xs ∈ L, Enumerated xs)
    (skip : ∀ xs ∈ L, xs ∉ triples)
    (loc : X → Interval) (marks : ∀ b, loc (mark b) = marked w j b)
    (p u d : X → ℚ) (H : ℚ) (nn : ∀ x, 0 ≤ p x)
    (un : ∀ x, 0 ≤ u x) (nd : ∀ x, 0 ≤ d x)
    (cap : ∀ b, p (mark b) ≤ ((r-earlier w j b : ℕ) : ℚ) / 2048)
    (direct : ∀ xs ∈ A, ∀ a, ∑ x ∈ retained xs.toFinset,
      arcEdge w j (loc a) x / Direct.surcharge x ≤ d a)
    (large : ∀ a g, ∑ x, largeArray w j (loc a) g x ≤ units g * u a)
    (small : ∀ a g, ∑ x, smallArray w j (loc a) (g,x) ≤ Contacts.Sieve.Small.factor g * u a)
    (front : ((upperRef 29 r (5-j) false Q29.K).getD z 0 : ℚ) / SCALE ≤ H) :
    Donor.namedHeads U (firstSites U) (firstWeight P 1 j w 1) p (excess loc) H
      (fun a => 26 * u a + d a) := by
  have data := live_data («P» := P) w j L z
  have info := live_info («P» := P) w j L z
  refine Ref.Column.ordinary_heads A j z hz
    (fun xs h => en xs (data xs h).1) (fun xs h => skip xs (data xs h).1)
    (fun xs h => (data xs h).2.2.1) (fun xs h => (data xs h).2.2.2)
    (fun xs h => (data xs h).2.1) (liveMenu P w j) U (live_sub P w j L z)
    (firstSites U) (fun y => largeSites U y (Ref.Column.innerSites y.1.toFinset))
    (smallSites U) (fun y => largeSites U y (retained y.1.toFinset))
    (firstWeight P 1 j w 1) p d H (excess loc) (fun a => largeArray w j (loc a))
    (fun a => smallArray w j (loc a)) u (excess_nn loc)
    (fun a => largeArray_nn w j (loc a)) (fun a => smallArray_nn w j (loc a))
    un large small nd (live_off P w j L z) ?_ ?_ ?_ ?_ ?_ ?_ front
  · exact fun y _ => mul_nonneg (first_nn P 1 j w 1 zero_le_one y)
      (prod_nonneg fun x _ => nn x)
  · intro y hy
    refine marker_cover (info y hy).1 (en _ (info y hy).2.2.1).distinct _ _ ?_
    intro x hx
    by_cases inside : Contacts.Sieve.Large.interior x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,inside⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,inside⟩)
  · exact fun y hy => array_direct w j loc marks (info y hy).1 d
      (direct _ (mem_sigma.mp hy).1)
  · exact fun y hy => array_cost w j r p nn cap y (info y hy).1 (info y hy).2.1
  · exact fun y hy => array_large w j loc marks (info y hy).1
      (Ref.Column.innerSites y.1.toFinset) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  exact fun y hy => array_small w j loc marks (info y hy).1 (info y hy).2.2.2

#print axioms live_ordinary
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
