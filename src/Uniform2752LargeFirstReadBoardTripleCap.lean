import Uniform2752LargeFirstReadBoardTripleSites
import Uniform2752LargeFirstReadHeadIndexed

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

def arcEdge (w : Path) (j : ℕ) (v : Interval) (x : Arc) :=
  firstEdge w j v x.1.val x.2.val

theorem triple_cap (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (nd : y.1.Nodup) (nil : P.len y.1 = 0)
    (d : X → ℚ) (bound : ∀ a, ∑ x ∈ y.1.toFinset, arcEdge w j (loc a) x ≤ d a)
    (S : Finset X) :
    Donor.assignCost (excess loc) S (firstSites D y) ≤ ∏ a ∈ S, d a := by
  rw [triple_sites hy nd nil]
  have cap (a : X) (_ : a ∈ S) : ∑ x : ↥y.1.toFinset, excess loc (atLarge hy x) a / (1 : ℚ) ≤ d a := by
    simp only [div_one,edge_large w j loc marks]
    have h := bound a
    rw [← sum_attach] at h
    exact h
  have step := Donor.direct_image (excess loc) (excess_nn loc) S (atLarge hy)
    (atLarge_inj hy) (fun _ => 1) d (fun _ => le_rfl) cap
  simpa only [prod_const_one,one_mul] using step

#print axioms triple_cap
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
