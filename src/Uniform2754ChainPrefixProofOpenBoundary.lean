import Uniform2754ChainPrefixProofOpenGroup
import Uniform2754ChainRepairGapClass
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
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

structure Boundary where
  y : ℤ
  count : ℕ
  tiles : List Tile
  repeats : Finset Tile

def Boundary.read (y : ℤ) (xs ys : Demand n) : Boundary :=
  ⟨y,xs.length,(xs++ys).map forget,GapEdges.seen (xs++ys)⟩

def Boundary.form (n : ℕ) (b : Boundary) : Pattern :=
  ⟨b.tiles,rekey (b.tiles.map fun z => Sum.inl (β:=Fin n) (fromTile b.tiles b.repeats z)),
    (b.tiles.toFinset \ b.repeats).card,
    ∑ z ∈ b.repeats, (10-(fromTile b.tiles b.repeats z).1)⟩

theorem readForm {xs ys : Demand n} (y : ℤ) (e : Regular (xs++ys)) :
    code (xs++ys) = (Boundary.read y xs ys).form n := by
  have count := congrArg Finset.card e.firsts
  rw [card_image_of_injOn e.headInj] at count
  unfold code
  rw [←keyLinks e.nd,e.roles,count,e.bits]
  rfl
#print axioms readForm
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
