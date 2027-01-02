import Uniform2752LargeFirstReadBoardLiveData
import Uniform2752LargeFirstReadRouteThreeHeads
import Uniform2752LargeFirstReadRouteOrdinary
import Uniform2752LargeFirstReadEdgeRoot

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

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

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem live_triple (en : ∀ xs ∈ L, Enumerated xs) (tri : L ⊆ triples)
    (loc : X → Interval) (marks : ∀ b, loc (mark b) = marked w j b)
    (p d : X → ℚ) (H : ℚ) (nn : ∀ x, 0 ≤ p x) (nd : ∀ x, 0 ≤ d x)
    (cap : ∀ b, p (mark b) ≤ ((r-earlier w j b : ℕ) : ℚ) / 2048)
    (bound : ∀ xs ∈ A, ∀ a, ∑ x ∈ xs.toFinset, arcEdge w j (loc a) x ≤ d a)
    (front : ((upperRef q r (6-k.val-j) true (FirstBooks.K q)).getD z 0 : ℚ) / SCALE ≤ H) :
    Donor.namedHeads U (firstSites U) (firstWeight P k j w 1) p (excess loc) H d := by
  have sub : A ⊆ Ref.Column.allowedThree k j z := by
    intro xs hx
    obtain ⟨mem,tag,_,start⟩ := live_data k w j L z xs hx
    exact mem_filter.mpr ⟨tri mem,tag,start⟩
  refine Ref.Column.triple_heads k A j z sub (liveMenu P k w j) U (live_sub P k w j L z)
    (firstSites U) (firstWeight P k j w 1) p d (excess loc) H nd
    (live_off P k w j L z) ?_ ?_ front
  · intro y hy
    obtain ⟨mem,live,hl,_⟩ := live_info k w j L z y hy
    exact triple_cost k w j r p nn cap y mem live (triples_full _ (tri hl)).1
      (Ref.Column.triple_len q _ (tri hl))
  intro y hy S
  obtain ⟨mem,_,hl,_⟩ := live_info k w j L z y hy
  exact triple_cap w j loc marks mem (en _ hl).distinct (Ref.Column.triple_len q _ (tri hl))
    d (bound _ (mem_sigma.mp hy).1) S

theorem live_ordinary (lo : 29 ≤ q) (hiq : q ≤ 45) (hz : z < 7) (en : ∀ xs ∈ L, Enumerated xs)
    (skip : ∀ xs ∈ L, xs ∉ triples)
    (loc : X → Interval) (marks : ∀ b, loc (mark b) = marked w j b)
    (p u d : X → ℚ) (H : ℚ) (nn : ∀ x, 0 ≤ p x)
    (un : ∀ x, 0 ≤ u x) (nd : ∀ x, 0 ≤ d x)
    (cap : ∀ b, p (mark b) ≤ ((r-earlier w j b : ℕ) : ℚ) / 2048)
    (direct : ∀ xs ∈ A, ∀ a, ∑ x ∈ retained xs.toFinset,
      arcEdge w j (loc a) x / Direct.surcharge x ≤ d a)
    (large : ∀ a g, ∑ x, largeArray w j (loc a) g x ≤ units g * u a)
    (small : ∀ a g, ∑ x, smallArray w j (loc a) (g,x) ≤ Contacts.Sieve.Small.factor g * u a)
    (front : ((upperRef q r (6-k.val-j) false (FirstBooks.K q)).getD z 0 : ℚ) / SCALE ≤ H) :
    Donor.namedHeads U (firstSites U) (firstWeight P k j w 1) p (excess loc) H
      (fun a => 26 * u a + d a) := by
  have data := live_data («P» := P) k w j L z
  have info := live_info («P» := P) k w j L z
  refine Ref.Column.ordinary_heads k lo hiq A j z hz
    (fun xs h => en xs (data xs h).1) (fun xs h => skip xs (data xs h).1)
    (fun xs h => (data xs h).2.2.1) (fun xs h => (data xs h).2.2.2)
    (fun xs h => (data xs h).2.1) (liveMenu P k w j) U (live_sub P k w j L z)
    (firstSites U) (fun y => largeSites U y (Ref.Column.innerSites y.1.toFinset))
    (smallSites U) (fun y => largeSites U y (retained y.1.toFinset))
    (firstWeight P k j w 1) p d H (excess loc) (fun a => largeArray w j (loc a))
    (fun a => smallArray w j (loc a)) u (excess_nn loc)
    (fun a => largeArray_nn w j (loc a)) (fun a => smallArray_nn w j (loc a))
    un large small nd (live_off P k w j L z) ?_ ?_ ?_ ?_ ?_ ?_ front
  · exact fun y _ => mul_nonneg (first_nn P k j w 1 zero_le_one y)
      (prod_nonneg fun x _ => nn x)
  · intro y hy
    refine marker_cover (info y hy).1 (en _ (info y hy).2.2.1).distinct _ _ ?_
    intro x hx
    by_cases inside : Contacts.Sieve.Large.interior x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,inside⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,inside⟩)
  · exact fun y hy => array_direct w j loc marks (info y hy).1 d
      (direct _ (mem_sigma.mp hy).1)
  · exact fun y hy => array_cost k w j r p nn cap y (info y hy).1 (info y hy).2.1
  · exact fun y hy => array_large w j loc marks (info y hy).1
      (Ref.Column.innerSites y.1.toFinset) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  exact fun y hy => array_small w j loc marks (info y hy).1 (info y hy).2.2.2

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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
