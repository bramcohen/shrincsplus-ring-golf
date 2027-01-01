import Uniform2752LargeFirstReadBoardLiveData
import Uniform2752LargeFirstReadRouteThreeHeads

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

#print axioms live_triple
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
