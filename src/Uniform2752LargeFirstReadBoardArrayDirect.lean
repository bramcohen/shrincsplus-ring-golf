import Uniform2752LargeFirstReadBoardArrayCover
import Uniform2752InteriorBandSurcharges

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable [Fintype F] [Fintype N] {y : Bundle P}

theorem array_direct (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (d : X → ℚ)
    (bound : ∀ a, ∑ x ∈ retained y.1.toFinset, arcEdge w j (loc a) x / Direct.surcharge x ≤ d a)
    (S : Finset X) :
    Donor.assignCost (excess loc) S (largeSites D y (retained y.1.toFinset)) ≤
      Sieve.Family.premium y.1.toFinset * ∏ a ∈ S, d a := by
  let R := retained y.1.toFinset
  have sub : R ⊆ y.1.toFinset := filter_subset _ _
  rw [large_image hy sub,Sieve.Family.premium,← prod_attach R]
  refine Donor.direct_image (excess loc) (excess_nn loc) S (selectedLarge hy sub)
    (selected_inj hy sub) (fun x => Direct.surcharge x.val) d
    (fun x => Direct.surcharge_ge x.val) ?_
  intro a _
  simp only [selectedLarge,edge_large w j loc marks]
  have eq := bound a
  rw [← sum_attach] at eq
  exact eq

#print axioms array_direct
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
