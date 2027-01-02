import ReaderGridSourceWalk2752
import ReaderMatchedChargeCount2752
import Uniform2752NonceTagTransport

/-! See ReaderInstalledFeeReplay2752.md. -/
namespace Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy
open ShrincsGolf
open Outer.Joint.ExtMeterB.Seed (Tp tapeAt)
open Channel.Live
set_option autoImplicit false

theorem cast_length_fields {sz : Sizes} {B : Type} {n m : ℕ}
    (c : Copy sz B n) (len : n = m) (p : Desk sz) :
    let c' : Copy sz B m := len ▸ c
    c'.tree = c.tree ∧ c'.digest = c.digest ∧ c'.lookup = c.lookup ∧
      (c'.Matches p ↔ c.Matches p) ∧
      ∀ j : Fin m, c'.tape j = c.tape (Fin.cast len.symm j) := by
  cases len
  exact ⟨rfl,rfl,rfl,Iff.rfl,fun _ => rfl⟩

theorem cast_length_tapeAt {sz : Sizes} {B : Type} {n m : ℕ}
    (c : Copy sz B n) (len : n = m) (es : History sz) :
    tapeAt (show Copy sz B m from len ▸ c).tape es = tapeAt c.tape es := by
  cases len
  rfl

#print axioms cast_length_fields
#print axioms cast_length_tapeAt
end Uniform2754.Compiler.Tape.ReaderService.VisibleDesk.Copy

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open _root_.Alias29.U2752 (images2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Ask Form rowFee tapeAt)
open Short2755.Windows (floorQ)
open CappedWriter (size programs)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening frame)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (Suffix)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
  (ReaderLeaf row7FeeSet r6ActiveSet row7FeeSet_card_of_matched rowFee_opportunity_le_matched
    row7FreeSet snapVisibleKey row7Mark_of_matched_ask)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (Bank request installationSeed)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.SourceObservation (gridObs gridPrefix joinTape joinTape_tail)
open ReaderService ReaderService.VisibleDesk
open _root_.Alias29.Contest (machinePrograms)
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

theorem installed_grid_copy_coordinates (hQ : 6 ≤ Q)
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (leaf : ReaderLeaf) (len : Q - 6 = (Q - 2) - 4) :
    let x := gridPaidCopy _ tagRow obsHead game g
    let c := paidCopy d hb Q x
    let y := gridObs T a D Q R (paidGridTemplate (Q := Q) d hb sites) obsHead (g.carrier.val,g.halves)
    let c' : Copy size T.B ((Q - 2) - 4) := len ▸ c
    c.tree = leaf.physical.tree programs a (Q - 2) → c.Matches leaf.desk →
    leaf.physical.tree programs a (Q - 2) = c'.tree ∧ c'.Matches leaf.desk ∧
      Panel.suffix y.2.2 = c'.tape ∧ y.2.1 = c'.digest ∧
      opening (config x.game) y.1 y.2.1 = c'.lookup := by
  intro x c y c' tree matchDesk
  obtain ⟨ht,hd,hl,hm,hs⟩ := c.cast_length_fields len leaf.desk
  refine ⟨tree.symm.trans ht.symm,hm.mpr matchDesk,?_,hd.symm,hl.symm⟩
  funext j
  rw [hs]
  exact panelSuffix_joinTape Q hQ
    (gridPrefix T a D Q R (paidGridTemplate (Q := Q) d hb sites) g.carrier.val) x.suffix j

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
  obtain ⟨tree',matched,tape,digest,lookup⟩ :=
    installed_grid_copy_coordinates d hb sites hQ tagRow obsHead game g leaf len tree matchDesk
  have path (j : ℕ) (_ : j < Q - 6) :
      c'.path j = Run (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) j :=
    (c.run_cast_length len j).trans (gridPaidCopy_run_installed d hb sites tagRow obsHead game g back j)
  exact row7FeeSet_card_of_matched B GD g.carrier a leaf x.game y c' len.symm
    (installed_upper_unframed (directRows d hb) Q sites back g.carrier) path matched
    tree' tape digest lookup

theorem installed_grid_opportunity_fee (hQ : 6 ≤ Q)
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (leaf : ReaderLeaf) :
    let x := gridPaidCopy _ tagRow obsHead game g
    let c := paidCopy d hb Q x
    let y := gridObs T a D Q R (paidGridTemplate (Q := Q) d hb sites) obsHead (g.carrier.val, g.halves)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    c.tree = leaf.physical.tree programs a (Q - 2) →
    c.Matches leaf.desk →
    rowFee (LiveFees.opportunityRow B GD g.carrier) (Q - 6) ≤
      ((row7FeeSet leaf.physical a x.game y).card : ℚ) * floorQ := by
  intro x c y B GD tree matchDesk
  have len : Q - 6 = (Q - 2) - 4 := by omega
  let c' : Copy size T.B ((Q - 2) - 4) := len ▸ c
  obtain ⟨tree', matched, tape, digest, lookup⟩ :=
    installed_grid_copy_coordinates d hb sites hQ tagRow obsHead game g leaf len tree matchDesk
  have path (j : ℕ) (_ : j < Q - 6) :
      c'.path j = Run (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) j :=
    (c.run_cast_length len j).trans (gridPaidCopy_run_installed d hb sites tagRow obsHead game g back j)
  exact rowFee_opportunity_le_matched B GD g.carrier a leaf x.game y c' len.symm
    path matched tree' tape digest lookup

theorem installed_grid_mark_of_ask (hQ : 6 ≤ Q)
    (tagRow : Rows T a D R → Option T.B)
    (obsHead : Rows T a D R → Starts × DigTab) (game : T.B → Game _root_.Alias29.Digest.Answer)
    (g : TaggedPaidGrid (Q := Q) (paidGridTemplate (Q := Q) d hb sites) tagRow)
    (back : LocalPool (Rows T a D (Tp (min 4 (Q - 2)) × R)) D (Q - 6) → Half → Half → Tables D)
    (leaf : ReaderLeaf) (target : List (Entry size) → Query → Finset _root_.Alias29.U2754.Digest.Answer)
    (j : Fin ((Q - 2) - 4)) {r : Query} {es : History size} :
    let x := gridPaidCopy _ tagRow obsHead game g
    let c := paidCopy d hb Q x
    let y := gridObs T a D Q R (paidGridTemplate (Q := Q) d hb sites) obsHead (g.carrier.val,g.halves)
    let B := installedDraw (directRows d hb) Q sites back
    let GD := WalkGates.installedGridData (directRows d hb) Q sites back
    c.tree = leaf.physical.tree programs a (Q - 2) → c.Matches leaf.desk →
    Ask (gridServiceP GD.Δ B.suffix g.carrier) (B.tree g.carrier) (B.labels g.carrier) j.val r es →
    frame r = none → r ≠ padding → cached r es = none → ¬ Form r →
    (tapeAt c.tape es).toFin ∈ target (c.entries es) r →
    j ∈ row7FreeSet leaf.physical a x.game y ∧
      let key := snapVisibleKey (leaf.physical.walkViews (machinePrograms images2752) a x.game y j)
      y.2.2 (Suffix.idx j) ∈ target key.1 key.2 := by
  intro x c y B GD tree matchDesk ask fr np miss nf mem
  have len : Q - 6 = (Q - 2) - 4 := by omega
  let c' : Copy size T.B ((Q - 2) - 4) := len ▸ c
  obtain ⟨tree',matched,tape,digest,lookup⟩ :=
    installed_grid_copy_coordinates d hb sites hQ tagRow obsHead game g leaf len tree matchDesk
  have path := (c.run_cast_length len j.val).trans
    (gridPaidCopy_run_installed d hb sites tagRow obsHead game g back j.val)
  obtain ⟨k,rel,runs⟩ := ask
  have ask' : Ask c'.source c'.tree Desk.labels j.val r es := ⟨k,rel,path.trans runs⟩
  have entries : c'.entries es = c.entries es := by
    obtain ⟨_,_,lookup',_,_⟩ := c.cast_length_fields len leaf.desk
    change es.map (annotate c'.lookup) = es.map (annotate c.lookup)
    rw [lookup']
  have mem' : (tapeAt c'.tape es).toFin ∈ target (c'.entries es) r := by
    rw [c.cast_length_tapeAt len es, entries]
    exact mem
  exact row7Mark_of_matched_ask a leaf x.game y c' matched tree' tape digest lookup
    target j ask' fr np miss nf mem'

#print axioms installed_grid_copy_coordinates
#print axioms installed_grid_mark_of_ask
#print axioms installed_grid_fee_count
#print axioms installed_grid_opportunity_fee
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
