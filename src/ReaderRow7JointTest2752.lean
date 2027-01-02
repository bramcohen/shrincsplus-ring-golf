import ReaderInstalledFeeReplay2752
import Uniform2752NonceJointBids
import Uniform2752NonceVisiblePanels

/-! Pay and mark on the same row-7 reader grid. See ReaderRow7JointTest2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open Short2755.Windows (floorQ)
open CappedWriter (size programs)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (ReaderLeaf)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
  (row7FeeSet rowFee_r6Row_le_card_floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (Bank request)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (installationSeed)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.SourceObservation (gridObs)
open ReaderService ReaderService.VisibleDesk
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

theorem installed_grid_fee_le_row7
    {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} {R : Type} [Fintype R] {Q : ℕ}
    [MemberTab (Member F T a D (Tp (min 4 (Q - 2)) × R)) D]
    (d : DirectData (Member F T a D (Tp (min 4 (Q - 2)) × R))) (hb : Bank.book ⊆ D)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (hQ : 6 ≤ Q) (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (leaf : ReaderLeaf) :
    let x := gridPaidCopy _ tagRow obsHead game g
    let c := paidCopy d hb Q x
    let y := gridObs (F := F) T a D Q R (paidGridTemplate (Q := Q) d hb sites) obsHead (g.carrier.val,g.halves)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    c.tree = leaf.physical.tree programs a (Q - 2) → c.Matches leaf.desk →
    LiveFees.installedFee B GD g.carrier.val g.halves.1 g.halves.2 ≤
      ((row7FeeSet leaf.physical a x.game y).card : ℚ) * floorQ := by
  intro x c y B GD tree matchDesk
  have count := installed_grid_fee_count d hb sites hQ tagRow obsHead game g back leaf tree matchDesk
  unfold LiveFees.installedFee
  rw [dif_pos g.carrier.property]
  refine (rowFee_r6Row_le_card_floorQ B GD g.carrier).trans ?_
  have nonneg : 0 ≤ floorQ := by unfold floorQ; positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) nonneg

#print axioms installed_grid_fee_le_row7
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open Stopped (signal)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Tags)
open Uniform2754.Compiler.Tape ReaderService
open ReaderService.MarkCapacity
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (projected)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3400000

theorem row7_joint_test
    {Z I : Type} [Fintype Z] {D : Finset Query}
    {T : Tags (RawTable × Experiment.Seed D) Z} {q : ℕ}
    (proj : TagLeafProjection T.B) (a : Adversary images2752.sizes) (hq : 4 ≤ q)
    (tag : I → T.B) (game : I → Game Answer) (atom : I → ReaderAtom q)
    (need : I → Prop) (cost : I → ℚ)
    (L : T.B → List (Entry images2752.sizes) → Query → Finset Answer)
    (capacity : ∀ b es r, ((L b es r).card : ℚ) ≤ 2^256 * physicalCap 7)
    (price : ∀ i, cost i ≤ ((row7FeeSet (proj.panels D T (tag i)) a (game i) (atom i)).card : ℚ) * floorQ)
    (hit : ∀ i, need i →
      let p := proj.panels D T (tag i)
      let pg := machinePrograms images2752
      signal (game i) ((p.tag pg a q).terminalCore (game i) (atom i)) ∨
        ∃ j ∈ row7FreeSet p a (game i) (atom i),
          let key := snapVisibleKey (p.walkViews pg a (game i) (atom i) j)
          (atom i).2.2 (Suffix.idx j) ∈ L (tag i) key.1 key.2) :
    ReaderLeaf.rowTest (machinePrograms images2752) a q proj.leaf tag game atom need
      (fun _ => 7) cost := by
  let pg := machinePrograms images2752
  let rows : T.B × ReaderLeaf.DeskKey → Fin 14 := fun _ => 7
  let target : ReaderLeaf.Target (T.B × ReaderLeaf.DeskKey) := fun k w => w ∈ L k.1 k.2.1 k.2.2
  let newProj := projected proj.leaf (fun k => ⟨rows k,true,target k⟩)
  have bid (b : T.B) (es : List (Entry images2752.sizes)) (r : Query) :
      (newProj.desk b).bid es r = ⟨7,true,fun w => w ∈ L b es r⟩ := rfl
  have covers (i : I) :=
    row7_covers newProj L bid capacity a hq (tag i) (game i) (atom i) (need i) (hit i)
  change ReaderLeaf.rowTest pg a q proj.leaf tag game atom need rows cost
  refine ⟨fun k => by change (7 : Fin 14) ∈ ({11,7,9,4,12,13} : Finset (Fin 14)); decide, ?_,?_⟩
  · apply (ReaderLeaf.pays_iff pg a q proj.leaf tag game atom rows cost target (fun _ _ => False)).mp
    exact fun i => (price i).trans (covers i).2
  · apply (ReaderLeaf.mark_feasible_iff pg a q proj.leaf tag game atom need rows).mp
    refine ⟨target,?_,fun i => (covers i).1⟩
    intro k
    change ((univ.filter (fun w : Answer => w ∈ L k.1 k.2.1 k.2.2)).card : ℚ) ≤ 2^256 * physicalCap 7
    have filtered : univ.filter (fun w : Answer => w ∈ L k.1 k.2.1 k.2.2) = L k.1 k.2.1 k.2.2 := by
      ext w
      simp
    rw [filtered]
    exact capacity k.1 k.2.1 k.2.2

#print axioms row7_joint_test
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
