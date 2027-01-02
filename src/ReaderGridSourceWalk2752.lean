import ReaderInstalledWalkGates2752
import Uniform2752NonceVisibleGrid
import Uniform2752NonceVisibleRun

/-! See ReaderGridSourceWalk2752.md. -/
namespace Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy
open ShrincsGolf
open Outer.Joint.ExtMeterB.Seed (Run)
set_option autoImplicit false

theorem run_cast_length {sz : Sizes} {B : Type} {n m : ℕ}
    (c : Copy sz B n) (len : n = m) (j : ℕ) :
    (show Copy sz B m from len ▸ c).path j = c.path j := by
  cases len
  rfl

#print axioms run_cast_length
end Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (Bank request installationSeed)
open _root_.Uniform2752.Reader.Prep (Tags)
open ReaderService (Desk)
open ReaderService.VisibleDesk
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} {R : Type} [Fintype R] {Q : ℕ}
    [MemberTab (Member F T a D (Tp (min 4 (Q - 2)) × R)) D]
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R))) (hb : Bank.book ⊆ D)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)

abbrev paidGridTemplate := plan (compiled (directRows d hb) Q) sites

theorem gridPaidCopy_run_installed
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D) :
    let c := paidCopy d hb Q (gridPaidCopy _ tagRow obsHead game g)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    ∀ j, c.path j = Run (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) j := by
  intro c B GD j
  have layerEq : GD.Δ g.carrier = B.layer g.carrier :=
    congrFun (WalkGates.installedGridData_Δ (directRows d hb) Q sites back) g.carrier
  have serviceEq : c.source = gridServiceP GD.Δ B.suffix g.carrier := by
    rw [gridServiceP, layerEq]
    rfl
  have treeEq : c.tree = B.tree g.carrier := rfl
  have labelsEq : Desk.labels = B.labels g.carrier := by
    funext l
    exact l.1.elim
  change Run c.source c.tree Desk.labels j = _
  rw [serviceEq, treeEq, labelsEq]

/-- Compare the installed walk with another draw by matching only the replies before the tested step. -/
theorem gridPaidCopy_replay_installed
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (ω : {w // (installedDraw (directRows d hb) Q sites back).usable w}) (stop : ℕ) :
    let c := paidCopy d hb Q (gridPaidCopy _ tagRow obsHead game g)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    let target := gridServiceP GD.Δ B.suffix ω
    c.tree = B.tree ω →
    (∀ i < stop, ∀ m k es rel, c.path i = ((Raw.sign m k, es), rel) →
      target.sign es m emptyView = c.payload es m) →
    (∀ i < stop, ∀ q k es rel, c.path i = ((Raw.ask q k, es), rel) → cached q es = none →
      target.answer es q emptyView = c.answer es q) →
    Run target (B.tree ω) (B.labels ω) stop =
      Run (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) stop := by
  intro c B GD target treeEq sign fresh
  have labelsEq : B.labels ω = Desk.labels := by
    funext l
    exact l.1.elim
  rw [← treeEq, labelsEq]
  exact (c.run_eq_of_replies target stop sign fresh stop le_rfl).trans
    (gridPaidCopy_run_installed d hb sites tagRow obsHead game g back stop)

/-- Compare two installed rows directly at the reached replies before the tested step. -/
theorem installed_pair_run_eq
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (ω ω' : {w // (installedDraw (directRows d hb) Q sites back).usable w}) (stop : ℕ) :
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    let source := gridServiceP GD.Δ B.suffix ω
    let target := gridServiceP GD.Δ B.suffix ω'
    let path := Run source (B.tree ω) (B.labels ω)
    B.tree ω = B.tree ω' →
    (∀ i < stop, ∀ m k es rel, path i = ((Raw.sign m k, es), rel) →
      target.sign es m emptyView = source.sign es m emptyView) →
    (∀ i < stop, ∀ q k es rel, path i = ((Raw.ask q k, es), rel) → cached q es = none →
      target.answer es q emptyView = source.answer es q emptyView) →
    Run target (B.tree ω') (B.labels ω') stop = path stop := by
  intro B GD source target path tree sign fresh
  have left : B.labels ω = Desk.labels := by
    funext i
    exact i.1.elim
  have right : B.labels ω' = Desk.labels := by
    funext i
    exact i.1.elim
  change Run target (B.tree ω') (B.labels ω') stop = Run source (B.tree ω) (B.labels ω) stop
  rw [← tree, left, right]
  have pathEq : path = Run source (B.tree ω) Desk.labels := congrArg (Run source (B.tree ω)) left
  rw [pathEq] at sign fresh
  exact Copy.service_run_eq_of_replies source target (B.tree ω) stop sign fresh stop le_rfl

#print axioms gridPaidCopy_run_installed
#print axioms gridPaidCopy_replay_installed
#print axioms installed_pair_run_eq
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
