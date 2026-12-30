import Uniform2752LargeFirstReadBoardPoint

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

variable {y : Bundle P}

def pointEdge (v : Interval) (g : Interval) :=
  if v.continued then 0 else (leg g v).delta / 2^(v.finish-v.start)

def firstEdge (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) :=
  pointEdge v (markerPoint w j i x)

theorem firstEdge_nn (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) :
    0 ≤ firstEdge w j v i x := by
  unfold firstEdge pointEdge
  split
  · exact le_rfl
  exact div_nonneg (Donor.Leg.nonneg _) (by positivity)

theorem edge_large (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (x : ↥y.1.toFinset) (a : X) :
    excess loc (atLarge hy x) a = firstEdge w j (loc a) x.val.1.val x.val.2.val := by
  rw [show excess loc (atLarge hy x) a = pointEdge (loc a) (loc (atLarge hy x)) from rfl,
    atLarge,marks]
  change pointEdge (loc a) (atMarker w j y (.inl (largeIndex y.1 x))) = _
  rw [point_large]
  rfl

theorem edge_small (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (i : Fin (P.len y.1)) (a : X) :
    excess loc (atSmall hy i) a =
      firstEdge w j (loc a) (6+(y.2 i).1.val) (y.2 i).2.val := by
  rw [show excess loc (atSmall hy i) a = pointEdge (loc a) (loc (atSmall hy i)) from rfl,
    atSmall,marks]
  change pointEdge (loc a) (atMarker w j y (.inr (smallIndex y i))) = _
  rw [point_small]
  rfl

#print axioms edge_large
#print axioms edge_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
