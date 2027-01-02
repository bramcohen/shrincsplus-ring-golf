import ReaderSourceObservation2752
import Uniform2752NonceVisibleTape

/-! See ReaderGridTape2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.SourceObservation (gridPrefix gridRow gridSuffix gridTag)
open ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} {R : Type} [Fintype R] {Q : ℕ}
    (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × R)))

abbrev LiveCarrier := Live F T a D P.aux (Q - 6)

def changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) : LiveCarrier (Q := Q) P :=
  let x := (P.link (Q - 6)).symm u
  (P.link (Q - 6)) (x.1,x.2.1,x.2.2.1,d)

theorem link_changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) :
    (P.link (Q - 6)).symm (changeGridSuffix P u d) =
      let x := (P.link (Q - 6)).symm u
      (x.1,x.2.1,x.2.2.1,d) :=
  (P.link (Q - 6)).symm_apply_apply _

theorem flatten_changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) :
    P.flatten (Q - 6) (changeGridSuffix P u d).val =
      let x := P.flatten (Q - 6) u.val
      ((x.1.1,x.1.2.1,d),x.2) :=
  (P.flatten (Q - 6)).apply_symm_apply _

theorem gridRow_changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) :
    gridRow (F := F) T a D Q R P (changeGridSuffix P u d).val = gridRow (F := F) T a D Q R P u.val := by
  simp only [gridRow, flatten_changeGridSuffix]

theorem gridPrefix_changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) :
    gridPrefix (F := F) T a D Q R P (changeGridSuffix P u d).val = gridPrefix (F := F) T a D Q R P u.val := by
  simp only [gridPrefix, flatten_changeGridSuffix]

theorem gridSuffix_changeGridSuffix (u : LiveCarrier (Q := Q) P) (d : Tp (Q - 6)) :
    gridSuffix (F := F) T a D Q R P (changeGridSuffix P u d).val = d := by
  simp only [gridSuffix, flatten_changeGridSuffix]

variable (tagRow : Rows T a D R → Option T.B)

structure TaggedPaidGrid where
  carrier : LiveCarrier (Q := Q) P
  halves : Half × Half
  tag : T.B
  tagged : gridTag (F := F) T a D Q R P tagRow (carrier.val,halves) = some tag

def TaggedPaidGrid.withTape (g : TaggedPaidGrid (Q := Q) P tagRow) (d : Tp (Q - 6)) :
    TaggedPaidGrid (Q := Q) P tagRow where
  carrier := changeGridSuffix P g.carrier d
  halves := g.halves
  tag := g.tag
  tagged := by
    simpa only [gridTag, gridRow_changeGridSuffix] using g.tagged

/-- Use the member and suffix of the actual live grid and its row observation. -/
def gridPaidCopy (obsHead : Rows T a D R → Starts × DigTab)
    (game : T.B → Game _root_.Alias29.Digest.Answer) (g : TaggedPaidGrid (Q := Q) P tagRow) :
    PaidCopy (Member F T a D (Tp (min 4 (Q - 2)) × R)) T.B (Q - 6) where
  member := ((P.link (Q - 6)).symm g.carrier).1
  suffix := gridSuffix (F := F) T a D Q R P g.carrier.val
  tag := g.tag
  head := obsHead (gridRow (F := F) T a D Q R P g.carrier.val)
  game := game g.tag

theorem gridPaidCopy_withTape (obsHead : Rows T a D R → Starts × DigTab)
    (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) P tagRow) (d : Tp (Q - 6)) :
    gridPaidCopy P tagRow obsHead game (TaggedPaidGrid.withTape P tagRow g d) =
      { gridPaidCopy P tagRow obsHead game g with suffix := d } := by
  simp only [gridPaidCopy, TaggedPaidGrid.withTape, link_changeGridSuffix,
    gridRow_changeGridSuffix, gridSuffix_changeGridSuffix]

variable [MemberTab (Member F T a D (Tp (min 4 (Q - 2)) × R)) D]

theorem taggedGrid_allTapes
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R))) (hb : Bank.book ⊆ D)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer) :
    AllTapes (fun g : TaggedPaidGrid (Q := Q) P tagRow => paidCopy d hb Q (gridPaidCopy P tagRow obsHead game g)) := by
  intro g tape
  refine ⟨TaggedPaidGrid.withTape P tagRow g tape,?_⟩
  exact congrArg (paidCopy d hb Q) (gridPaidCopy_withTape P tagRow obsHead game g tape)

#print axioms link_changeGridSuffix
#print axioms flatten_changeGridSuffix
#print axioms gridRow_changeGridSuffix
#print axioms gridPrefix_changeGridSuffix
#print axioms gridSuffix_changeGridSuffix
#print axioms gridPaidCopy_withTape
#print axioms taggedGrid_allTapes
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
