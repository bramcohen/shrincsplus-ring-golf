import Uniform2754ChainPrefixProofOpenFinite
import Uniform2754ChainRepairGapLayout
import Uniform2754ChainRepairGapTrailSides
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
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
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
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
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
