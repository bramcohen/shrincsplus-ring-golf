import Uniform2754ChainPrefixProofOpenScalar
import Uniform2754ChainRepairGapTrailMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk
instance boundaryEq : DecidableEq Boundary := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 150000

def boundaryChoicesAt (y : ℤ) (a b : List Tile) : Finset Boundary :=
  (a++b).toFinset.powerset.image (fun s => Boundary.mk y a.length (a++b) s)

theorem choiceCost (g : ℕ) (p : ℚ) (y : ℤ) (a b : List Tile) (nd : (a++b).Nodup) :
    (∑ u ∈ boundaryChoicesAt y a b, sectionWeight g p u) =
      Walk.charge (wholeTile g p) a * Walk.charge (wholeTile g p) b := by
  unfold boundaryChoicesAt
  rw [sum_image (by intro i _ j _ h;exact congrArg Boundary.repeats h),sectionSum _ _ _ _ _ nd]
  simp only [Walk.charge,List.map_append,List.prod_append]

theorem choiceID {y : ℤ} {z : List Tile × List Tile} {a : Boundary}
    (h : a ∈ boundaryChoicesAt y z.1 z.2) : (a.tiles.take a.count,a.tiles.drop a.count) = z := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  simp

def dayMenu (y : ℤ) (X Y : Finset (List Tile)) :=
  (X ×ˢ Y).biUnion (fun z => boundaryChoicesAt y z.1 z.2)

theorem dayCost (g : ℕ) (p : ℚ) (y : ℤ) (X Y : Finset (List Tile))
    (nd : ∀ a ∈ X, ∀ b ∈ Y, (a++b).Nodup) :
    (∑ u ∈ dayMenu y X Y, sectionWeight g p u) =
      (∑ a ∈ X, Walk.charge (wholeTile g p) a) * ∑ b ∈ Y, Walk.charge (wholeTile g p) b := by
  have dis : Set.PairwiseDisjoint ((X ×ˢ Y : Finset (List Tile × List Tile)) : Set (List Tile × List Tile))
      (fun z => boundaryChoicesAt y z.1 z.2) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun a h k => ne
      ((choiceID (z:=i) h).symm.trans (choiceID (z:=j) k))
  rw [dayMenu,sum_biUnion dis,sum_product,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b hb => choiceCost _ _ _ _ _ (nd a ha b hb)
#print axioms dayCost
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
