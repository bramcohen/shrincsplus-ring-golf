import ReaderGridSourceWalk2752
import ReaderMatchedChargeCount2752
import Uniform2752NonceTagTransport

/-! See ReaderInstalledFeeReplay2752.md. -/
namespace Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy
open ShrincsGolf
open Outer.Joint.ExtMeterB.Seed (Tp)
set_option autoImplicit false

theorem cast_length_fields {sz : Sizes} {B : Type} {n m : ℕ}
    (c : Copy sz B n) (len : n = m) (p : Desk sz) :
    let c' : Copy sz B m := len ▸ c
    c'.tree = c.tree ∧ c'.digest = c.digest ∧ c'.lookup = c.lookup ∧
      (c'.Matches p ↔ c.Matches p) ∧
      ∀ j : Fin m, c'.tape j = c.tape (Fin.cast len.symm j) := by
  cases len
  exact ⟨rfl,rfl,rfl,Iff.rfl,fun _ => rfl⟩

#print axioms cast_length_fields
end Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size programs)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (Suffix)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
  (ReaderLeaf row7FeeSet r6ActiveSet row7FeeSet_card_of_matched)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (Bank request installationSeed)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.SourceObservation (gridObs gridPrefix joinTape joinTape_tail)
open ReaderService ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

private theorem panelSuffix_joinTape (Q : ℕ) (hQ : 6 ≤ Q)
    (p : Tp (min 4 (Q - 2))) (s : Tp (Q - 6)) (j : Fin (Q - 2 - 4)) :
    Panel.suffix (joinTape Q p s) j = s ⟨j.val,by omega⟩ := by
  change BitVec.ofFin ((joinTape Q p s) ⟨j.val + 4,by omega⟩) = _
  have idx : (⟨j.val + 4,by omega⟩ : Fin (Q - 2)) = Suffix.idx j :=
    Fin.ext (Nat.add_comm _ _)
  rw [idx]
  change BitVec.ofFin (Suffix.tailTape (joinTape Q p s) j) = _
  rw [joinTape_tail Q hQ p s] <;> rfl

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} {R : Type} [Fintype R] {Q : ℕ}
    [MemberTab (Member F T a D (Tp (min 4 (Q - 2)) × R)) D]
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R))) (hb : Bank.book ⊆ D)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)

theorem installed_grid_fee_count (hQ : 6 ≤ Q)
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (leaf : ReaderLeaf) :
    let x := gridPaidCopy _ tagRow obsHead game g
    let c := paidCopy d hb Q x
    let y := gridObs T a D Q R (paidGridTemplate (Q := Q) d hb sites) obsHead (g.carrier.val,g.halves)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    c.tree = leaf.physical.tree programs a (Q - 2) →
    c.Matches leaf.desk →
    (r6ActiveSet B GD g.carrier).card ≤ (row7FeeSet leaf.physical a x.game y).card := by
  intro x c y B GD tree matchDesk
  have len : Q - 6 = (Q - 2) - 4 := by omega
  let c' : Copy size T.B ((Q - 2) - 4) := len ▸ c
  obtain ⟨ht,hd,hl,hm,hs⟩ := c.cast_length_fields len leaf.desk
  have tape : Panel.suffix y.2.2 = c'.tape := by
    funext j
    rw [hs]
    exact panelSuffix_joinTape Q hQ
      (gridPrefix T a D Q R (paidGridTemplate (Q := Q) d hb sites) g.carrier.val) x.suffix j
  have path (j : ℕ) (_ : j < Q - 6) :
      c'.path j = Run (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) j :=
    (c.run_cast_length len j).trans (gridPaidCopy_run_installed d hb sites tagRow obsHead game g back j)
  apply row7FeeSet_card_of_matched B GD g.carrier a leaf x.game y c' len.symm
    (installed_upper_unframed (directRows d hb) Q sites back g.carrier) path (hm.mpr matchDesk)
  · exact tree.symm.trans ht.symm
  · exact tape
  · exact hd.symm
  · exact hl.symm

#print axioms installed_grid_fee_count
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
