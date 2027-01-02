import Uniform2754ChainPrefixProofOpenFinite
import Uniform2754ChainRepairGapLayout
import Uniform2754ChainRepairGapTrailSides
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
section
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}



def flaggedCost (g : ℕ) (u : Boundary) :=
  (∏ z ∈ u.tiles.toFinset \ u.repeats, tileRate (3*g+2) z * GapEdges.edge z) *
  ∏ z ∈ u.repeats, tileRate (3*g+2) z * GapEdges.aliasFee z

theorem flaggedNN (g : ℕ) (u : Boundary) : 0 ≤ flaggedCost g u := by
  exact mul_nonneg (prod_nonneg fun z _ => mul_nonneg (by unfold tileRate; positivity)
    (zero_le_one.trans (edgePos z))) (prod_nonneg fun z _ =>
    mul_nonneg (by unfold tileRate; positivity) (aliasNN z))

theorem flaggedLE (g : ℕ) {xs ys : Demand n} (y : ℤ) (reg : Regular (xs++ys)) :
    (∏ z ∈ ((xs++ys).map forget).toFinset, tileRate (3*g+2) z) *
      (1/2:ℚ)^extraBits (xs++ys) ≤ flaggedCost g (Boundary.read y xs ys) := by
  have bd := reg.reuseBound
  rw [← prod_image reg.headInj,reg.firsts] at bd
  refine (mul_le_mul_of_nonneg_left bd
    (prod_nonneg fun z _ => by unfold tileRate; positivity)).trans (le_of_eq ?_)
  simp only [flaggedCost,Boundary.read,prod_mul_distrib]
  rw [← prod_sdiff reg.subset (f:=tileRate (3*g+2))]
  ring

def listedBoundary (n : ℕ) (u : Boundary) :=
  ∃ (y : ℤ) (xs ys : Demand n), Regular (xs++ys) ∧ u = Boundary.read y xs ys

def gapAmount (g : ℕ) (M : ℕ → ℚ) (u : Boundary) :=
  flaggedCost g u * gapShifted g (u.tiles.toFinset \ u.repeats).card M

theorem gapShiftNN (g d : ℕ) {M : ℕ → ℚ} (nn : ∀ t, 0 ≤ M t) :
    0 ≤ gapShifted g d M := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun r _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (nn _))

theorem flaggedPrice (g : ℕ) {M : ℕ → ℚ} (nn : ∀ t, 0 ≤ M t)
    {u : Boundary} (ok : listedBoundary n u) :
    stencil g (u.form n) M ≤ gapAmount g M u := by
  obtain ⟨y,xs,ys,reg,rfl⟩ := ok
  rw [splitStencil]
  apply mul_le_mul_of_nonneg_right _ (gapShiftNN _ _ nn)
  have h := flaggedLE g y reg
  rw [reg.bits] at h
  exact h
#print axioms flaggedPrice
end SheetMass
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}




def freshTile (g : ℕ) (p : ℚ) (z : Tile) :=
  tileRate (3*g+2) z * GapEdges.edge z * p
def returnTile (g : ℕ) (z : Tile) := tileRate (3*g+2) z * GapEdges.aliasFee z
def wholeTile (g : ℕ) (p : ℚ) (z : Tile) := returnTile g z + freshTile g p z

def sectionWeight (g : ℕ) (p : ℚ) (u : Boundary) :=
  (∏ z ∈ u.repeats, returnTile g z) * ∏ z ∈ u.tiles.toFinset \ u.repeats, freshTile g p z

theorem exactSection (g : ℕ) (p : ℚ) (u : Boundary) :
    sectionWeight g p u = flaggedCost g u * p^(u.tiles.toFinset \ u.repeats).card := by
  unfold sectionWeight flaggedCost freshTile returnTile
  simp only [prod_mul_distrib,prod_const]
  ring

theorem sectionNN {p : ℚ} (h : 0 ≤ p) (g : ℕ) (u : Boundary) : 0 ≤ sectionWeight g p u := by
  rw [exactSection]
  exact mul_nonneg (flaggedNN _ _) (by positivity)

theorem wholeNN {p : ℚ} (h : 0 ≤ p) (g : ℕ) (z : Tile) : 0 ≤ wholeTile g p z := by
  unfold wholeTile returnTile freshTile
  exact add_nonneg (mul_nonneg (by unfold tileRate; positivity) (aliasNN z))
    (mul_nonneg (mul_nonneg (by unfold tileRate; positivity) (zero_le_one.trans (edgePos z))) h)

theorem sectionSum (g : ℕ) (p : ℚ) (y : ℤ) (d : ℕ) (l : List Tile) (h : l.Nodup) :
    (∑ s ∈ l.toFinset.powerset, sectionWeight g p ⟨y,d,l,s⟩) =
    Forest.Walk.charge (wholeTile g p) l := by
  have a : (∏ z ∈ l.toFinset, wholeTile g p z) = Forest.Walk.charge (wholeTile g p) l := by
    unfold Forest.Walk.charge
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.nodup_cons] at h
      rw [List.toFinset_cons,prod_insert (by simpa using h.1 : z∉l.toFinset),ih h.2]
      rfl
  rw [←a]
  exact (Finset.prod_add (returnTile g) (freshTile g p) l.toFinset).symm
#print axioms sectionSum
end SheetMass
end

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
