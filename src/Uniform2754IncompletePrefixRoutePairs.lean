import Uniform2754IncompletePrefixSides
import Uniform2754IncompletePrefixRoutes
import Uniform2754IncompletePrefixReturnCode
import Uniform2754IncompletePrefixTwoReturns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def routePairs (q L : ℕ) (y : ℤ) : Finset (List Spot × List Spot) :=
  (routes (intervals.side y) (slotsHere 1 11) ((L:ℤ)-1) y (q+2) (-1) 0).biUnion fun a =>
    ((routes ((intervals.flip 2048).side (2048-y-L)) (slotsHere 1 11) L (2048-y-L)
      (q+2-a.length) (-1) 0).filter (fun b => (a++b).Nodup)).image (Prod.mk a)

theorem regularMarks (d : ↥(catalog j k L q)) : GapEdges.Regular d.val.marks :=
  GapEdges.regular (fitsSample d).split

theorem pairMem (d : ↥(catalog j k L q)) :
    (d.val.left.map Cover.forget,d.val.right.map Cover.forget) ∈ routePairs q L d.val.start := by
  have bound := routeLength (regularMarks d)
  rw [marks,List.length_append] at bound
  have nd := (regularMarks d).nd
  rw [marks,List.map_append] at nd
  have tiles := tileMem d
  simp only [marks,List.map_append,List.mem_append] at tiles
  refine mem_biUnion.mpr ⟨d.val.left.map Cover.forget,routeMem _ _ (leftTrail d)
    (fun z h => tiles z (Or.inl h)) _ (by rw [List.length_map]; omega),?_⟩
  refine mem_image.mpr ⟨d.val.right.map Cover.forget,mem_filter.mpr ⟨?_,nd⟩,rfl⟩
  exact routeMem _ _ (rightTrail d) (fun z h => tiles z (Or.inr h)) _
    (by rw [List.length_map,List.length_map]; omega)

#print axioms pairMem
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
