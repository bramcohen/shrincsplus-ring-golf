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

theorem scaled_large (w : Path) (j : ℕ) (v : Interval) (b : Bool)
    (dest : v.continued = false → Reads.target w v b) (g : Fin 3) :
    ∑ x, largeArray w j v g x ≤ Sieve.Large.units g *
      headRate v (interiorRate b (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  refine scale_sum v univ _ (largeArray w j (shortHead v) g) _ _ ?_
    (rate_large w j (shortHead v) b good g)
  intro x
  unfold largeArray
  split
  · exact first_scale w j v _ _
  split <;> simp

theorem scaled_small (w : Path) (j : ℕ) (v : Interval) (b : Bool)
    (dest : v.continued = false → Reads.target w v b) (g : Fin 3) :
    ∑ x, smallArray w j v (g,x) ≤ Sieve.Small.factor g *
      headRate v (interiorRate b (v.start-j)) := by
  by_cases fresh : v.continued = false
  swap
  · have yes : v.continued = true := by cases h : v.continued <;> simp_all
    simp [largeArray,smallArray,arcEdge,firstEdge,pointEdge,yes,headRate]
  have good := dest fresh
  refine scale_sum v univ _ (fun x => smallArray w j (shortHead v) (g,x)) _ _ ?_
    (rate_small w j (shortHead v) b good g)
  intro x
  unfold smallArray
  split
  · exact first_scale w j v _ _
  split <;> simp

#print axioms scaled_large
#print axioms scaled_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
