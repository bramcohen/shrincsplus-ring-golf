import Uniform2752LargeFirstReadEdgeScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem scaled_direct (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : v.continued = false → Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤
      headRate v (directRate false g (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  have cap := rate_direct w j (shortHead v) g good S m ok
  rw [← one_mul (headRate _ _)]
  refine scale_sum v (retained S) _ (fun x => arcEdge w j (shortHead v) x / Direct.surcharge x)
    1 _ ?_ (by rw [one_mul]; exact cap)
  intro x
  unfold arcEdge
  rw [first_scale w j v]
  split
  · exact zero_div _
  exact div_right_comm _ _ _

theorem scaled_triple (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : v.continued = false → Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ headRate v (directRate true g (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  rw [← one_mul (headRate _ _)]
  refine scale_sum v S _ (arcEdge w j (shortHead v)) 1 _
    (fun x => first_scale w j v x.1.val x.2.val) ?_
  rw [one_mul]
  exact rate_triple w j (shortHead v) g good S m ok early

#print axioms scaled_direct
#print axioms scaled_triple
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
